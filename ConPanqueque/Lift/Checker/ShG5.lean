import ConPanqueque.Lift.Checker.ShG4

/-!
# the group: a λ and its expansion

What a function needs that opens one variable and puts it *at* the top of the scratch stack, which does not go up (`one_wp`, `back_wp`); `sc_eta`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op vs : List Nat} {t : Nat} {m0 mc : W → W} {g0 gc : Gs}

/-- `Nst`, and the whole stack is as it was. -/
structure NstA (m0 : W → W) (g0 : Gs) (t : Nat) (vs : List Nat) (mc : W → W) (gc : Gs) (m : W → W) (g : Gs) : Prop extends Nst m0 g0 t vs mc gc m g where
  all : ∀ k, 143881404416 ≤ k → k < 148176371712 → m (nw k) = mc (nw k)

theorem NstA.cla : Cla (NstA m0 g0 t vs mc gc) := fun _ _ _ _ h h' => ⟨Nst.clp _ _ _ _ h.toNst h'.toStp, fun k h1 h2 => (h'.all k h1 h2).trans (h.all k h1 h2)⟩

theorem NstA.arb {m : W → W} {g : Gs} {b n : Nat} {v : Nat → Expr} (h : NstA m0 g0 t vs mc gc m g) (hv : Arb mc gc.D b n v) : Arb m g.D b n v := hv.mono h.up.D h.all

theorem At.nst {s : St σ} {g : Gs} (h : At p (NstA m0 g0 t vs mc gc) φ N s g) : At p (Nst m0 g0 t vs mc gc) φ N s g := ⟨h.inv, h.r.toNst, h.ffi, h.clk⟩

/-- **The stack as it is**: variables may be opened. -/
theorem same_at (K : Kx p φ X) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) : At p (Nst s.mem g t [] s.mem g) φ N s g :=
  Nst.ent K.hY.fr K.hY.dm hG hA (fun _ _ _ _ => rfl) (hG.ss _ _ hA.r) (Nat.le_refl _)

/-- And back. -/
theorem back_at (K : Kx p φ X) (hG : Cg R op t) {s0 s : St σ} {g : Gs} (h0 : At p R φ N s0 g0) (hA : At p (Nst s0.mem g0 t [] mc gc) φ N s g) : At p R φ N s g ∧ Up g0 g := by
  have h := Nst.out K.hY.fr K.hY.dm hG h0 hA
  have e : s0.mem (nw 68719477760) = s.mem (nw 68719477760) := by
    have h1 := hG.ss _ _ h0.r
    have h2 := hA.r.top
    unfold ssp at h1 h2
    exact (nw_eq h1).trans (nw_eq h2).symm
  have i : ∀ (m : W → W) (a : W), upd1 m a (m a) = m := fun m a => funext fun q => by
    by_cases c : q = a
    · rw [c, upd1_self]
    · rw [upd1_ne _ _ c]
  rw [e, i] at h; exact h

theorem ld_top' (K : Kx p φ X) {m : W → W} {g : Gs} (h : Nst m0 g0 t vs mc gc m g) : ld64 p.C m 68719477760 = some (nw t) := by
  rw [show (68719477760 : W) = nw 68719477760 from rfl, ld64_nw K.hY.dm (by decide) (by decide) (by decide), ← h.top]
  exact congrArg some (nw_eq rfl)

/-- **One term is put at the top.** -/
theorem one_wp (K : Kx p φ X) {s : St σ} {g : Gs} (h0 : 143881404416 ≤ ssp m0) (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) (ht : t ≤ 148176367616) (ht8 : t % 8 = 0) {u : Nat} {x : Expr}
    (hu : g.D u = some x) {k : PM σ α} {Q : α → St σ → Prop} {v : Nat → Expr}
    (hk : ∀ s', At p (NstA m0 g0 t vs s'.mem g) φ N s' g → Arb s'.mem g.D t 1 (cons x v) → wp k Q X s') : wp (PM.upd (fun x => st32 p.C x (nw t) (nw u)) k) Q X s := by
  have hC := K.hY.dm
  have u32 := hA.inv.rows.lt32 hu
  have hl := hA.r.le
  have ne : ∀ j, j < 2 ^ 64 → j ≠ t → w32 s.mem t (nw u) (nw j) = s.mem (nw j) := fun j h1 h2 => w32_ne _ (by omega) h1 (by omega)
  have h := Nst.wr (m' := w32 s.mem t (nw u)) (t' := t) K.hY.fr hC h0 hA (fun j h1 h2 h3 => ne j h1 (by omega)) ?_ hA.r.le
  · refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (hk _ ⟨h.inv, ⟨h.r, fun _ _ _ => rfl⟩, h.ffi, h.clk⟩ ⟨by omega, by omega, by omega, fun j hj => ?_⟩)
    obtain rfl : j = 0 := by omega
    show g.D (rd (w32 s.mem t (nw u)) (t + 4 * (1 - 1 - 0))) = _
    rw [show t + 4 * (1 - 1 - 0) = t by omega, rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt u32]; exact hu
  · have h := hA.r.top; unfold ssp at h
    show (w32 s.mem t (nw u) (nw 68719477760)).toNat = t
    rw [ne 68719477760 (by decide) (by omega)]; exact h

end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

theorem ins1 {v : Nat → Expr} {x : Expr} (e : Expr) : ins (cons x v) 1 e 0 = e.instantiate1 x := (inst_ins e 0).symm

theorem step_eta (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b : Nat) (T A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some (.lam T A)) (hb : g.D b = some B) (sa : Sb op (.lam T A)) (sb : Sb op B) :
    wp (Nm.l_sc_eta p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv (.lam T A) B))) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  show wp (PM.retS _) _ _ _
  fds K.ctx
  refine wp_retS (wp_seqS (wp_callN hA.clk (fun _ => sc_hd_wp K.hY hA.dec hb) ?_))
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  have hA := hA.dec
  revert hA hcl; generalize s.dec = s; intro hcl hA
  obtain ⟨tg, _, _, _, r, t1, -, -, -, r1, -⟩ := hA.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun q => wp_pure ?_) fun _ => wp_pure (Bo.no hA (Up.refl _)))
  have neu : B.ioNeutral = true := by
    unfold Expr.ioNeutral
    generalize B.getAppFn = H at hh r
    cases r <;> first | rfl | exact absurd q (by decide)
  refine cFc hA (fun hc => (ih _ hc).inf R op t hG _ _ b B false hA.dc hb sb) fun s1 g1 r1 C1 h1 u1 c1 c2 c3 c4 => wp_popS (wp_seqS ?_)
  refine cFc h1 (fun hc => (ih _ hc).whnf R op t hG _ _ r1 C1 h1.dc c1 (sb.sub c4 c3)) fun s2 g2 r2 C2 h2 u2 d1 d2 d3 d4 => wp_pure ?_
  have sC := (sb.sub c4 c3).sub d4 d3
  have u2 := u1.trans u2
  obtain ⟨tg', x1, x2, _, r', t1', -, -, -, r1', x3, x4, -⟩ := h2.inv.dec hC d1
  refine wp_ev r1' (wp_ite (fun _ => wp_pure (Bo.no h2 u2)) fun q => ?_)
  obtain rfl := (tgt t1' (by decide)).1 (Classical.not_not.1 q)
  cases r' with | @pi _ _ _ T2 B2 x5 x6 =>
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := h2.inv.rdBn' (k := 5) hC (u2.D _ _ ha)
  obtain ⟨bT, bA⟩ := bn_bd (k := 5) (by decide) (sa.bd 0)
  obtain ⟨bT2, bB2⟩ := bn_bd (k := 6) (by decide) (sC.bd 0)
  have sT : Sb op T := ⟨Nat.le_zero.1 bT.1, bT.2.2⟩
  have sT2 : Sb op T2 := ⟨Nat.le_zero.1 bT2.1, bT2.2.2⟩
  refine wp_ev y3 (wp_ev x3 (wp_seqS (cBo h2 (fun hc => (ih _ hc).eq R op t hG _ _ y1 x1 T T2 h2.dc y5 x5 sT sT2) fun w s3 g3 h3 u3 ok1 => wp_ite (fun _ => wp_pure (Bo.no h3 (u2.trans u3))) fun q1 => wp_pure ?_)))
  have ok1 := ok1 q1
  have uu := u2.trans u3
  obtain ⟨z1, _, z3, -, z5, -⟩ := h3.inv.rdBn' (k := 5) hC (uu.D _ _ ha)
  refine wp_ev z3 (open_wp K.hY K.hS K.hφ (same_at K hG h3) z5 fun u s4 g4 h4 u4 du uf uw => ?_)
  rw [(hG.op _ _ h3.r).1, List.append_nil] at uf
  have hG' : ∀ {mc gc}, Cg (Nst s3.mem g3 t [u] mc gc) (op ++ [u]) t := fun {mc gc} => by rw [← (hG.op _ _ h3.r).1]; exact Nst.cg tk
  refine wp_ev (ld_top' K h4.r) (one_wp K (v := fun _ => default) (by rw [hG.ss _ _ h3.r]; omega) h4 tk.2.2 tk.1 du fun s5 h5 ar => ?_)
  have vv := uu.trans u4
  obtain ⟨_, z2, -, z4, -, z6⟩ := h5.inv.rdBn' (k := 5) hC (vv.D _ _ ha)
  have mo : ∀ x ∈ op, x ∈ op ++ [u] := fun _ h => List.mem_append_left _ h
  have sv : ∀ j, j < 1 → Sb (op ++ [u]) (NM.Sh.cons (.fvar u T) (fun _ => default) j) := Sb.cons (n := 0) (fun j hj => absurd hj (Nat.not_lt_zero j)) sT
  refine wp_ev z4 (wp_popS (cA h5 (sc_inst_wp K.ctx K.hY K.hS NstA.cla K.hφ h5.dec z6 (h5.dec.r.arb ar) bA.2.1 bA.1) fun s6 g6 a1 h6 u6 e1 => wp_popS ?_))
  have v6 := vv.trans u6
  refine wp_mk NstA.cla.clo h6 (sc_mka_wp K.hY K.hS h6.dec.inv (K.hφ.same h6.dec.ffi) (v6.D _ _ hb) (u6.D _ _ du)) ?_
  rintro _ s7 ⟨g7, b1, rfl, e2, h7, u7⟩
  have v7 := v6.trans u7
  obtain ⟨_, w2, -, w4, -, w6⟩ := h7.inv.rdBn' (k := 6) hC ((((u3.trans u4).trans u6).trans u7).D _ _ d1)
  refine wp_ev w4 (wp_popS (cA h7 (sc_inst_wp K.ctx K.hY K.hS NstA.cla K.hφ h7.dec w6 (h7.dec.r.arb ar) bB2.2.1 bB2.1) fun s8 g8 t2 h8 u8 e3 => wp_popS ?_))
  rw [ins1] at e1 e3
  have S1 : Sb (op ++ [u]) (A.instantiate1 (.fvar u T)) := by rw [← ins1 (v := fun _ => default)]; exact (bA.mono mo).ins sv
  have S3 : Sb (op ++ [u]) (B2.instantiate1 (.fvar u T)) := by rw [← ins1 (v := fun _ => default)]; exact (bB2.mono mo).ins sv
  have S2 : Sb (op ++ [u]) (.app B (.fvar u T)) := ⟨show max (NM.rng B) 0 = 0 by rw [sb.1]; rfl, fun l q => by
    rw [Expr.fvarLeaves] at q; exact (List.mem_append.1 q).elim ((sb.mono mo).2 l) ((Sb.fvar sT).2 l)⟩
  have ff := ((u4.trans u6).trans u7).trans u8
  -- the variable is closed
  have cls : ∀ {v : List W} {mc : W → W} {gc : Gs} {s' : St σ} {g' : Gs} {Q : SR → St σ → Prop}, (∀ w s', Bo p R φ N g (Der p.env (.cv (.lam T A) B)) w s' → Q (.retv w) s') → At p (Nst s3.mem g3 t [u] mc gc) φ N s' g' → (v.getD 0 0 ≠ 0 → Der p.env (.cv (.lam T A) B)) →
      wp (((Nm.l_sc_close p.C 1).call (fun _ => PM.pure (SR.norm v)) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) Q X s' := fun {v mc gc s' g' Q} hQ h ok =>
    wp_seqS (close_wp (n := 1) K.hY K.hS K.hφ h rfl fun _ s2 g2 h2 u2 => wp_pure (wp_pure (hQ _ _ (by
      obtain ⟨q1, q2⟩ := back_at K hG h3 h2
      exact ⟨g2, q1, uu.trans q2, ok⟩))))
  refine cBo h8.nst (fun hc => (ih _ hc).eq _ _ _ hG' _ _ a1 b1 _ _ h8.nst.dc ((u7.trans u8).D _ _ e1) (u8.D _ _ e2) S1 S2) fun w s9 g9 h9 u9 ok2 => wp_popS (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => ?_))
  · refine cls ?_ h9 fun c => absurd q c
    exact fun _ _ h => h
  refine cFc h9 (fun hc => (ih _ hc).inf _ _ _ hG' _ _ a1 _ true h9.dc (((u7.trans u8).trans u9).D _ _ e1) S1) fun s10 g10 r3 C3 h10 u10 f1 f2 f3 f4 => wp_popS ?_
  refine cBo h10 (fun hc => (ih _ hc).eq _ _ _ hG' _ _ r3 t2 _ _ h10.dc f1 ((u9.trans u10).D _ _ e3) (S1.sub f4 f3) S3) fun w2 s11 g11 h11 u11 ok3 => wp_pure ?_
  refine cls ?_ h11 fun c => ?_
  · exact fun _ _ h => h
  · have o1 : Opens u T A := ⟨uw, fun l q c => uf (c ▸ (bA.2.2 l q).1)⟩
    have o2 : Opens u T B2 := ⟨uw, fun l q c => uf (c ▸ (bB2.2.2 l q).1)⟩
    exact .cvEta o1 o2 (fun l q c => uf (c ▸ (sb.2 l q).1)) neu (.tyRed c2 d2) ok1 (ok2 q) f2 (ok3 c)

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_eta
