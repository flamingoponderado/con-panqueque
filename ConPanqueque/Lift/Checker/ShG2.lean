import ConPanqueque.Lift.Checker.ShG1

/-!
# the group: fields, numbers, arguments

`sc_pred`, and from the group with less clock `sc_fld`, `sc_dproj`, `sc_uc`, `sc_nat`, `sc_eqargs`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem shl_or {v d k : Nat} (hd : d < 2 ^ k) (h : v * 2 ^ k < 2 ^ 64) : nw v <<< k ||| nw d = nw (d + 2 ^ k * v) := by
  rw [nw_shl h, BitVec.or_comm, nw_or hd h]

theorem nop_it {P : Prop} [Decidable P] {a r : Expr} {o : Option Expr} {Q : Expr → Prop} (ha : Q a) (ho : o = some r → Q r) (h : (if P then some a else o) = some r) : Q r := by
  by_cases c : P
  · rw [ite_eq_left c] at h; cases h; exact ha
  · rw [ite_eq_right c] at h; exact ho h

theorem nop_lf {c : Name} {x y : Nat} {r : Expr} (h : natOpResult c x y = some r) : r.fvarLeaves = [] ∧ NM.rng r = 0 := by
  have q0 : ∀ n, (Expr.lit (.natVal n)).fvarLeaves = [] ∧ NM.rng (.lit (.natVal n)) = 0 := fun _ => ⟨by simp [Expr.fvarLeaves], rfl⟩
  have q1 : ∀ n, (Expr.const n []).fvarLeaves = [] ∧ NM.rng (.const n []) = 0 := fun _ => ⟨by simp [Expr.fvarLeaves], rfl⟩
  unfold natOpResult at h
  revert h
  iterate 13 refine nop_it (Q := fun r => r.fvarLeaves = [] ∧ NM.rng r = 0) (q0 _) ?_
  iterate 2 refine nop_it (Q := fun r => r.fvarLeaves = [] ∧ NM.rng r = 0) (q1 _) ?_
  exact fun h => nomatch h

/-- The answer of an operation has only declared constants. -/
theorem nop_res {env : Env} {k : Nat} (hk : k < 14) {x y : Nat} {r : Expr} (h : natOpResult (nops.getD k default) x y = some r) (hl : natLitStored env = true)
    (hb : k = 4 ∨ k = 5 → (env.find? boolTrueName).isSome = true ∧ (env.find? boolFalseName).isSome = true) : r.constsResolve env = true := by
  have q0 : ∀ n, (Expr.lit (.natVal n)).constsResolve env = true := fun _ => hl
  have q1 : k = 4 ∨ k = 5 → ∀ (P : Prop) [Decidable P], (Expr.const (if P then boolTrueName else boolFalseName) []).constsResolve env = true := fun c P _ => by
    simp only [Expr.constsResolve]; split
    · exact (hb c).1
    · exact (hb c).2
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;> cases h <;> first | exact q0 _ | exact q1 (.inl rfl) _ | exact q1 (.inr rfl) _

theorem nops_prms : ∀ k, k < 14 → (68719477272 + 8 * k, nops.getD k default) ∈ prms := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [prms, nops]

theorem leaves_fn : ∀ {e : Expr}, LeavesSub e.getAppFn e := by
  intro e
  induction e with
  | app f a ih _ => intro l hl; rw [Expr.fvarLeaves]; exact List.mem_append_left _ (ih l hl)
  | _ => exact fun _ h => h

theorem leaves_mkAppN {T : Expr} {as : List Expr} : ∀ {F : Expr}, LeavesSub F T → (∀ a ∈ as, LeavesSub a T) → LeavesSub (Expr.mkAppN F as) T := by
  induction as with
  | nil => exact fun h _ => h
  | cons a as ih =>
    intro F h h'
    refine ih (fun l hl => ?_) fun b hb => h' b (List.mem_cons_of_mem _ hb)
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.1 hl).elim (h l) (h' a (List.mem_cons_self ..) l)

theorem Lams.leaves {j : Nat} {F B : Expr} (h : Lams j F B) : LeavesSub B F := by
  induction h with
  | zero => exact fun _ h => h
  | succ _ ih => intro l hl; exact ih l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hl)

theorem BetaR.leaves {F E T : Expr} {as : List Expr} (h : BetaR F as E) (hF : LeavesSub F T) (ha : ∀ a ∈ as, LeavesSub a T) : LeavesSub E T := by
  obtain ⟨j, B, h1, h2, -, rfl⟩ := h
  refine leaves_mkAppN (fun l hl => ?_) fun a h => ha a (List.mem_of_mem_drop h)
  rcases leaves_ins _ _ hl with h | ⟨i, hi, h⟩
  · exact hF l (h2.leaves l h)
  · unfold argV at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
    exact ha _ (List.getElem_mem _) l h

theorem rng_app0 {F Y : Expr} (h : NM.rng (.app F Y) = 0) : NM.rng F = 0 ∧ NM.rng Y = 0 := by
  have : max (NM.rng F) (NM.rng Y) = 0 := h
  omega

theorem Sb.app {op : List Nat} {F Y : Expr} (h : Sb op (.app F Y)) : Sb op F ∧ Sb op Y :=
  ⟨⟨(rng_app0 h.1).1, fun l q => h.2 l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ q)⟩, (rng_app0 h.1).2, fun l q => h.2 l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ q)⟩

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- **`sc_pred`**: 0, or the number before. -/
theorem sc_pred_wp (K : Kx p φ X) (hR : Clo R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    wp (Nm.l_sc_pred p.C (nw e)) (fun w s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ ∃ r Y, w = nw r ∧ g'.D r = some Y ∧ LeavesSub Y E ∧ (NM.rng E = 0 → NM.rng Y = 0) ∧
      ((∃ k, E = .lit (.natVal (k + 1)) ∧ Y = .lit (.natVal k)) ∨ E = .app (.const natSuccName []) Y))) X s := by
  have hC := K.hY.dm
  obtain ⟨t, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_ite (fun q => ?_) fun _ => wp_retS (wp_seqS ?_))
  · obtain rfl := (tgt t1 (by decide)).1 q
    cases r
    refine wp_ev r2 (wp_ite (fun _ => wp_pure ⟨g, hA, Up.refl _, .inl rfl⟩) fun q => wp_ev r2 (wp_retS ?_))
    have q : a ≠ 0 := fun c => q (by rw [c]; rfl)
    rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega)]
    refine wp_mk hR hA (mkNat_wp K.hY K.hS hA.dec.inv (K.hφ.same hA.dec.ffi) (x := a - 1) (by omega)) fun w s' h => wp_pure ?_
    obtain ⟨g', r, e1, h1, h2, h3⟩ := h
    exact ⟨g', h2, h3, .inr ⟨r, _, e1, h1, fun _ h => (by simp [Expr.fvarLeaves] at h), fun _ => rfl, .inl ⟨a - 1, by rw [show a - 1 + 1 = a by omega], rfl⟩⟩⟩
  · have no : ∀ {v : List W}, wp (PM.pure (SR.norm v)) (seqQ (fun _ : List W => PM.pure (SR.retv (0 : W))) (retQ fun w s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ ∃ r Y, w = nw r ∧ g'.D r = some Y ∧ LeavesSub Y E ∧ (NM.rng E = 0 → NM.rng Y = 0) ∧
      ((∃ k, E = .lit (.natVal (k + 1)) ∧ Y = .lit (.natVal k)) ∨ E = .app (.const natSuccName []) Y))) X) X s := wp_pure (wp_pure ⟨g, hA, Up.refl _, .inl rfl⟩)
    refine wp_ite (fun q => ?_) fun _ => no
    obtain rfl := (tgt t1 (by decide)).1 q
    cases r with | @app _ _ _ F Y h1 h2 h3 h4 h5 h6 =>
    obtain ⟨t', a', b', c', r', t1', a1', b1', -, r1', r2', r3', -⟩ := hA.inv.dec hC h1
    refine wp_ev r2 (wp_ev r1' (wp_ite (fun q => ?_) fun _ => no))
    obtain rfl := (tgt t1' (by decide)).1 q
    cases r' with | const k1 l1 =>
    obtain ⟨z, z1, z2, z3⟩ := K.hT.ldP hC hA.inv (k := 68719477264) (x := natSuccName) (by simp [prms]) (by decide) (by decide) (by decide)
    refine wp_ev r2' (wp_ev z1 (wp_ite (fun q => ?_) fun _ => no))
    obtain rfl := (nw_iff (by omega) (by omega)).1 q
    refine wp_ev r3' (wp_ite (fun q => ?_) fun _ => no)
    obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 q
    refine wp_ev r3 (wp_pure ⟨g, hA, Up.refl _, .inr ⟨b, Y, rfl, h2, fun _ h => (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ h), fun h => (rng_app0 h).2, .inr ?_⟩⟩)
    rw [z3, (K.hS.ok _ _ hA.inv).1.lvls0]

theorem step_fld (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (sn i : Nat) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) (hs : sn < 2 ^ 27) (hi : i < 2 ^ 32) :
    wp (Nm.l_sc_fld p.C (nw sn) (nw i) (nw e)) (FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, -⟩ := hA.inv.dec hC he
  have e32 := hA.inv.rows.lt32 he
  have e0 := (hA.inv.lt_sn he).1
  have pj : ∀ {s1 : St σ} {g1 : Gs} {c : Nat} {C : Expr} {Q : SR → St σ → Prop}, (∀ w s', FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·) w s' → Q (.retv w) s') → At p R φ N s1 g1 → Up g g1 → g1.D c = some C → Der p.env (.rd E C) → LeavesSub C E → NM.rng C = 0 →
      wp (PM.call (Nm.l_sc_projf p.C (nw sn) (nw i) (nw c)) (fun w => PM.pure (SR.retv w)) PM.throw) Q X s1 := fun hQ h1 u1 c1 c2 c3 c4 =>
    wp_callN h1.clk (fun _ => sc_projf_wp K.hY K.hT h1.dec hs hi c1 c4) fun w s2 _ q => wp_pure (hQ _ _ (q.up u1 c3 fun Y _ _ d => .rdTrans (.rdArg c2) (by rw [← u1.A.name]; exact d)))
  refine wp_ev r1 (wp_ev rfl (wp_ite (fun q => ?_) fun _ => wp_retS (pj (fun _ _ h => h) hA (Up.refl _) he .rdRefl LeavesSub.rfl' hE.1)))
  have hv : isVar E = false := by
    have : tg = 4 ∨ tg = 3 ∨ tg = 7 ∨ tg = 12 := Classical.byContradiction fun h => by
      have n1 : nw tg ≠ 4 := fun c => h (.inl ((tgt t1 (by decide)).1 c))
      have n2 : nw tg ≠ 3 := fun c => h (.inr (.inl ((tgt t1 (by decide)).1 c)))
      have n3 : nw tg ≠ 7 := fun c => h (.inr (.inr (.inl ((tgt t1 (by decide)).1 c))))
      have n4 : nw tg ≠ 12 := fun c => h (.inr (.inr (.inr ((tgt t1 (by decide)).1 c))))
      rw [ite_eq_left n1, ite_eq_left n2, ite_eq_left n3, ite_eq_left n4] at q
      exact absurd q (by decide)
    rcases this with h | h | h | h <;> subst h <;> cases r <;> rfl
  refine wp_ev (hA.inv.cw hC he).2.2 (wp_retS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => wp_popS ?_)))
  · generalize hk : (nw i <<< (27 : Nat) ||| nw sn) <<< (32 : Nat) ||| nw e = key
    have hkey : i < 32 → key = nw (e + 2 ^ 32 * (sn + 2 ^ 27 * i)) := fun h => by
      rw [← hk, shl_or hs (by omega), shl_or e32 (by omega)]
    -- what follows when nothing was found
    have rest : ∀ {s1 : St σ} {Q : SR → St σ → Prop}, (∀ w s', FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·) w s' → Q (.retv w) s') → At p R φ N s1 g → wp (PM.ev (fun s => ld32 p.C s.mem (98784247808 + nw sn <<< (2 : Nat))) fun v => PM.ev (fun s => ld8 p.C s.mem (94489280512 + v <<< (7 : Nat) + 1)) fun v =>
        (if v &&& 16 = 0 then PM.pure (SR.norm [0, key, nw tg, nw sn, nw i, nw e]) else (Nm.l_sc_run p.C (nw e) 1 (nw sn <<< (32 : Nat) ||| nw i + 1)).call (fun w => PM.pure (SR.norm ([0, key, nw tg, nw sn, nw i, nw e].set 0 w))) PM.throw).seqS fun x =>
          (if x.getD 0 0 = 0 then PM.pure (SR.norm x) else (if x.getD 4 0 < 32 then (Nm.l_tab_put p.C 68720001472 (x.getD 1 0) (x.getD 0 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.retv (x.getD 0 0))).seqS fun x =>
            (Nm.l_sc_whnf p.C (x.getD 5 0)).call (fun w => PM.popS List.tail ((Nm.l_sc_projf p.C (x.getD 3 0) (x.getD 4 0) w).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw)
        Q X s1 := fun {s1 Q} hQ h1 => by
      obtain ⟨Rl, row⟩ := K.hT.row
      obtain ⟨w, hw⟩ := row _ _ h1.inv sn hs
      obtain ⟨fl, f1, f2, -⟩ := hw.fl
      refine wp_ev hw.ix (wp_ev f1 (wp_seqS ?_))
      have last : ∀ {s2 : St σ} {g2 : Gs}, At p R φ N s2 g2 → Up g g2 → wp (PM.pure (SR.norm [0, key, nw tg, nw sn, nw i, nw e])) (seqQ (fun x : List W => (if x.getD 0 0 = 0 then PM.pure (SR.norm x) else (if x.getD 4 0 < 32 then (Nm.l_tab_put p.C 68720001472 (x.getD 1 0) (x.getD 0 0)).call (fun _ => PM.pure (SR.norm x)) PM.throw else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.retv (x.getD 0 0))).seqS fun x =>
            (Nm.l_sc_whnf p.C (x.getD 5 0)).call (fun w => PM.popS List.tail ((Nm.l_sc_projf p.C (x.getD 3 0) (x.getD 4 0) w).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw) Q X) X s2 := fun h2 u2 =>
        wp_pure (wp_seqS (wp_pos rfl (wp_pure (cFc h2 (fun hc => (ih _ hc).whnf R op t hG _ _ e E h2.dc (u2.D _ _ he) hE) fun s3 g3 r C h3 u3 c1 c2 c3 c4 => wp_popS (pj hQ h3 (u2.trans u3) c1 c2 c3 c4)))))
      refine wp_ite (fun _ => last h1 (Up.refl _)) fun q => ?_
      obtain ⟨c0, sn', s1', w1, w2, w3⟩ : ∃ c0 sn', sn' < 2 ^ 27 ∧ c0 < 2 ^ 32 ∧ nw sn <<< (32 : Nat) ||| nw i + 1 = nw (c0 + 2 ^ 32 * sn') ∧ (c0 = 0 ∧ sn' ≠ 0 ∨ c0 = i + 1 ∧ sn' = sn) := by
        rw [show (1 : W) = nw 1 from rfl, nw_add]
        by_cases q : i + 1 < 2 ^ 32
        · exact ⟨i + 1, sn, hs, q, by rw [shl_or q (by omega)], .inr ⟨rfl, rfl⟩⟩
        · have q : i + 1 = 2 ^ 32 * 1 := by omega
          have o1 : sn ||| 1 < 2 ^ 27 := Nat.or_lt_two_pow hs (by decide)
          refine ⟨0, sn ||| 1, o1, by decide, ?_, .inl ⟨rfl, fun c => by have := @Nat.right_le_or sn 1; omega⟩⟩
          rw [q, show nw (2 ^ 32 * 1) = nw 1 <<< (32 : Nat) from by decide, ← BitVec.shiftLeft_or_distrib]
          have : nw sn ||| nw 1 = nw (sn ||| 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_or, nw64 (by omega), nw64 (by decide), nw64 (by omega)]
          rw [this, nw_shl (by omega), Nat.zero_add]
      have hf : c0 ≠ 0 → ∃ tb, p.env.findTable? (g.A.name sn') = some tb := fun q' => by
        rcases w3 with ⟨c, -⟩ | ⟨-, c⟩
        · exact absurd c q'
        · rw [c]; exact f2 q
      have hn : c0 + 2 ^ 32 * sn' ≠ 0 := by omega
      refine wp_callN h1.clk (Q' := FcW p R φ s1.dec.clock g E sn' c0) (fun hc => ?_) fun w' s2 _ q2 => ?_
      · show wp (Nm.l_sc_run p.C (nw e) 1 (nw sn <<< (32 : Nat) ||| nw i + 1)) _ _ _
        rw [w2]; exact (ih _ hc).runF R op t hG s1.dec g e E 1 sn' c0 h1.dc he hE s1' w1 hn hf
      · obtain ⟨g2, h2, u2, h3⟩ := q2.le h1.dec.clk
        by_cases z : w' = 0
        · rw [z]; exact last h2 u2
        · obtain ⟨z1, r, e1, h4⟩ := h3.resolve_left z
          obtain ⟨c1, c2⟩ := w3.resolve_left fun c => z1 c.1
          subst c1 e1
          rw [c2] at h4
          refine wp_pure (wp_seqS (wp_neg z (wp_seqS ?_)))
          have fin : ∀ {s3 : St σ}, At p R φ N s3 g2 → FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·) (nw r) s3 := fun h => ⟨g2, h, u2, .inr ⟨r, rfl, h4⟩⟩
          refine wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure (hQ _ _ (fin h2)))
          have q := (nw_lt (a := i) (b := 32) (by omega) (by decide)).1 q
          show wp (PM.call (Nm.l_tab_put p.C 68720001472 key (nw r)) _ _) _ _ _
          rw [hkey q]
          exact scf_put_wp K.hY hc K.hφ h2 q hs ⟨e32, by omega⟩ (u2.D _ _ he) (by rw [u2.A.name]; exact h4) fun w s3 h3 => wp_pure (wp_pure (hQ _ _ (fin h3)))
    refine wp_popS (wp_seqS (wp_ite (fun q => wp_seqS ?_) fun _ => wp_pure ?_))
    · have q := (nw_lt (a := i) (b := 32) (by omega) (by decide)).1 q
      have hk2 := hkey q
      subst hk2
      show wp (PM.call (Nm.l_tab_get p.C 68720001472 _) _ _) _ _ _
      rw [show (([nw tg, nw sn, nw i, nw e].getD 2 0 <<< (27 : Nat) ||| [nw tg, nw sn, nw i, nw e].getD 1 0) <<< (32 : Nat) ||| [nw tg, nw sn, nw i, nw e].getD 3 0) = nw (e + 2 ^ 32 * (sn + 2 ^ 27 * i)) from hk]
      refine scf_get_wp K.hY hA q hs ⟨e32, by omega⟩ he fun w s1 h1 f1 => wp_pure (wp_ite (fun q => ?_) fun q => wp_pure ?_)
      · have q : w = 0 := q
        rw [q]; exact wp_pure (rest (fun _ _ h => h) h1)
      · exact ⟨g, h1, Up.refl _, f1⟩
    · show wp _ _ _ _
      rw [show (([nw tg, nw sn, nw i, nw e].getD 2 0 <<< (27 : Nat) ||| [nw tg, nw sn, nw i, nw e].getD 1 0) <<< (32 : Nat) ||| [nw tg, nw sn, nw i, nw e].getD 3 0) = key from hk]
      exact rest (fun _ _ h => h) hA
  · obtain ⟨C, c1, c2, c3, c4⟩ := (hA.inv.cells.at_ _ _ he).wh hv hE.1 fun c => q (by rw [c]; rfl)
    exact pj (fun _ _ h => h) hA (Up.refl _) c1 c2 c3 c4

theorem step_dproj (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_dproj p.C (nw e)) (FcO p R φ N g E (.rd E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  show wp (PM.retS _) _ _ _
  fds K.ctx
  refine wp_retS (wp_callN hA.clk (fun _ => sc_hd_wp K.hY hA.dec he) ?_)
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  have hA := hA.dec
  revert hA hcl; generalize s.dec = s; intro hcl hA
  obtain ⟨tg, a, b, c, r, t1, a1, b1, c1, r1, r2, r3, r4⟩ := hA.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun _ => wp_pure ⟨g, hA, Up.refl _, .inl rfl⟩) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  have hE' := Expr.mkAppN_getApp E
  have ra := rng_args hE.1
  generalize hf : E.getAppFn = F at hh r ra hE'
  cases r with | @proj _ _ _ U k1 k2 k3 =>
  have hl : LeavesSub (.proj (g.A.name a) c U) E := by rw [← hf]; exact leaves_fn
  have hU : Sb op U := ⟨ra.1, fun l q => hE.2 l (hl l (by rw [Expr.fvarLeaves]; exact q))⟩
  refine wp_ev r2 (wp_ev r4 (wp_ev r3 (wp_popS ?_)))
  refine cO hA (fun hc => (ih _ hc).fld R op t hG s.dec g b U a c hA.dc k2 hU k1 c1) (fun s1 g1 h1 u1 => wp_pos rfl (wp_pure ⟨g1, h1, u1, .inl rfl⟩)) fun s1 g1 r C h1 u1 d1 d2 d3 d4 d0 => wp_neg d0 (wp_popS ?_)
  refine wp_callN h1.clk (fun _ => sc_re_wp K.ctx K.hY K.hS hG.cl K.hφ h1.dec (hG.ssOk h1.dec.r) d1 (u1.D _ _ he) d4 hE.1) fun w s2 _ ⟨E', b1, g2, r2, e1, e2, h2, u2⟩ => wp_pure ?_
  have hC' : LeavesSub C E := LeavesSub.trans' d3 fun l q => hl l (by rw [Expr.fvarLeaves]; exact q)
  refine ⟨g2, h2, u1.trans u2, .inr ⟨r2, e1, E', e2, .rdTrans ?_ (b1.rd ra.2), b1.leaves hC' leaves_args, b1.rng d4 ra.2⟩⟩
  have := rd_mkAppN d2 E.getAppArgs
  rwa [hE'] at this

theorem step_uc (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) :
    wp (Nm.l_sc_uc p.C (nw e)) (fun w s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ ∃ c us cv v h, w = nw c ∧ c < 2 ^ 27 ∧ E.getAppFn = .const (g.A.name c) us ∧ p.env.find? (g.A.name c) = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  show wp (PM.retS _) _ _ _
  fds K.ctx
  refine wp_retS (wp_callN hA.clk (fun _ => sc_hd_wp K.hY hA.dec he) ?_)
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  have hA := hA.dec
  revert hA hcl; generalize s.dec = s; intro hcl hA
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun _ => wp_pure ⟨g, hA, Up.refl _, .inl rfl⟩) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  generalize hf : E.getAppFn = F at hh r
  cases r with | const k1 l1 =>
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv a k1
  refine wp_ev r2 (wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => wp_pure ⟨g, hA, Up.refl _, .inl rfl⟩) fun q => ?_)))
  obtain ⟨cv, v, hint, hd⟩ := kind_defn ((kindW (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨_, _, _, _, -, -, g1, -⟩ := hw.gen _ hd
  have n28 : cv.levelParams.length < 2 ^ 64 := Classical.byContradiction fun _ => by
    obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ hA.inv _ _ (hw.gen _ hd).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have : (ConstantInfo.defnInfo cv v hint).toConstantVal.levelParams.length = cv.levelParams.length := rfl
    omega
  obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ hA.inv _ l1
  refine wp_ev hw.ix (wp_ev g1 (wp_ev r3 (wp_ev ll1 (wp_ite (fun _ => wp_pure ⟨g, hA, Up.refl _, .inl rfl⟩) fun q => wp_popS (wp_seqS ?_)))))
  have hl : (g.A.lvls b).length = cv.levelParams.length := ((nw_iff n28 (by omega)).1 (Classical.not_not.1 q)).symm
  have yes : ∀ {s1 : St σ} {g1 : Gs} {z : W}, At p R φ N s1 g1 → Up g g1 → wp (PM.pure (SR.norm [nw a, nw h, nw e])) (seqQ (fun x : List W => PM.pure (SR.retv (x.getD 0 0))) (popQ (fun vs : List W => vs.tail.tail) (retQ fun w s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ ∃ c us cv v h, w = nw c ∧ c < 2 ^ 27 ∧ Expr.const (g.A.name a) (g.A.lvls b) = .const (g.A.name c) us ∧ p.env.find? (g.A.name c) = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length))) X) X s1 := fun h1 u1 =>
    wp_pure (wp_pure ⟨_, h1, u1, .inr ⟨a, _, cv, v, hint, rfl, k1, rfl, hd, hl⟩⟩)
  refine wp_callN hA.clk (fun _ => sc_isop_wp K.hY hc hA.dec hh) fun w s1 _ h1 => wp_ite (fun _ => yes (z := 0) h1 (Up.refl _)) fun _ => ?_
  obtain ⟨t', a', b', c', r', t1', a1', b1', -, r1', r2', r3', -⟩ := h1.inv.dec hC he
  refine wp_ev r1' (wp_ite (fun q => ?_) fun _ => yes (z := 0) h1 (Up.refl _))
  obtain rfl := (tgt t1' (by decide)).1 q
  cases r' with | @app _ _ _ F Y h1' h2 h3 h4 h5 h6 =>
  obtain ⟨t2, a2, b2, c2, r2, t12, a12, b12, -, r12, r22, r32, -⟩ := h1.inv.dec hC h1'
  refine wp_ev r2' (wp_ev r12 (wp_ite (fun q => ?_) fun _ => yes (z := 0) h1 (Up.refl _)))
  obtain rfl := (tgt t12 (by decide)).1 q
  cases r2 with | @app _ _ _ F Z i1 i2 i3 i4 i5 i6 =>
  refine wp_ev r2' (wp_ev r22 (wp_ite (fun q => ?_) fun _ => yes (z := 0) h1 (Up.refl _)))
  refine wp_ev r2' (wp_ev r32 (wp_ev r3' (wp_popS ?_)))
  refine cAn h1 (fun hc => (ih _ hc).blk R op t hG s1.dec g b2 b' Z Y h1.dc i2 h2 hE.app.1.app.2 hE.app.2) fun w s2 g2 h2 u2 => wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ⟨g2, h2, u2, .inl rfl⟩
  exact wp_pure (X := X) ⟨_, h2, u2, .inr ⟨a, _, cv, v, hint, rfl, k1, rfl, hd, hl⟩⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_pred_wp
#print axioms ConPanqueque.Lift.Sh.step_fld
#print axioms ConPanqueque.Lift.Sh.step_dproj
#print axioms ConPanqueque.Lift.Sh.step_uc
