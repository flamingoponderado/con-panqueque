import ConPanqueque.Lift.Checker.ShG23

/-!
# the head machine: the loop

`round`: one round, on any term.  `run_lp`: the loop.  `step_run`, `step_runF`: `sc_run`, for the term and for a field.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem tag57 {t : Nat} (ht : t < 64) : (1 : W) <<< BitVec.toNat (nw t) &&& 160 = 0 ↔ t ≠ 5 ∧ t ≠ 7 := by
  rw [nw64 (by omega)]
  have m : ∀ i : Fin 64, (1 : W) <<< i.val &&& 160 = 0 ↔ i.val ≠ 5 ∧ i.val ≠ 7 := by decide
  exact m ⟨t, ht⟩

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T t : Nat} {d : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {g : Gs}
variable (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ih ht tk hE

theorem case_const0 {s : St σ} {k : Name} {us : List Level} {e dl want : W} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const k us) as s.mem g) :
    wp (run_62 p.C [nw 3, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (popQ List.tail (RQ p φ N m0 g0 t E e want)) X s := by
  have hC := K.hY.dm
  have run0 : Run p φ N m0 g0 t E e want [0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] s := ⟨_, d, 0, x, top, sp, _, n, v, _, _, as, rfl, hA, hM⟩
  obtain ⟨-, c, ls, r1, -, c27, -, -, rfl, -⟩ := hA.inv.rdConst hC hM.dx
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv c c27
  have kl := kind_lt (p.env.find? (g.A.name c))
  delta run_62
  refine wp_ev r1 (wp_ev hw.ix (wp_ev hw.kd (wp_popS (wp_seqS (wp_ite (fun q => wp_seqS (wp_ite (fun _ => wp_pure run0) fun _ => wp_pure ?_)) fun _ => wp_pure ?_)))))
  · obtain ⟨cv, val, hint, hc⟩ := kind_defn ((nw_iff (b := 2) (by omega) (by decide)).1 q)
    exact case_defn K ih ht tk hE hA hM c27 hc r1 (fun _ _ _ _ _ h => h) fun _ _ _ _ _ h => h
  · delta run_61
    refine wp_seqS (wp_ite (fun _ => wp_pure run0) fun q => wp_pure ?_)
    obtain ⟨cv, mI, rP, isK, rules, hc⟩ := kind_rec ((nw_iff (b := 6) (by omega) (by decide)).1 (Classical.not_not.1 q))
    exact case_rec K ih ht tk hE hA hM c27 hc (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ h => h

/-- **One round**, where no application stands. -/
theorem round0 {s : St σ} {e dl want : W} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) (hn : ∀ F A, Y ≠ .app F A) :
    wp (run_68 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (RQ p φ N m0 g0 t E e want) X s := by
  have hC := K.hY.dm
  have run0 : Run p φ N m0 g0 t E e want [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] s := ⟨_, d, lw, x, top, sp, _, n, v, _, _, as, rfl, hA, hM⟩
  obtain ⟨tg, a1, a2, a3, rr, t1, -, -, -, r1, -⟩ := hA.inv.dec hC hM.dx
  by_cases h4 : tg = 4
  · subst h4; cases rr; exact absurd rfl (hn _ _)
  by_cases h1 : tg = 1
  · subst h1; cases rr; exact case_bvar K ht tk hA hM
  by_cases h12 : tg = 12
  · subst h12; cases rr; exact case_proj K ih ht tk hE hA hM
  have ne : ∀ {k : Nat}, k < 256 → tg ≠ k → ¬ nw tg = nw k := fun hk h c => h ((nw_iff (by omega) (by omega)).1 c)
  refine skip4 r1 (ne (by decide) h4) ?_
  delta run_67
  refine wp_seqS (wp_neg (ne (k := 1) (by decide) h1) (wp_pure ?_))
  delta run_66
  by_cases h5 : tg = 5
  · subst h5
    refine wp_pos (show BitVec.toNat (nw 5) < 64 by decide) (wp_seqS (wp_neg (show ¬ (1 : W) <<< BitVec.toNat (nw 5) &&& 160 = 0 by decide) (wp_seqS (wp_pos rfl (wp_ite (fun _ => wp_pure run0) fun _ => wp_pure ?_)))))
    exact case_bind K ih ht tk hE (.inl rfl) hA hM r1 fun _ _ h => h
  by_cases h7 : tg = 7
  · subst h7
    refine wp_pos (show BitVec.toNat (nw 7) < 64 by decide) (wp_seqS (wp_neg (show ¬ (1 : W) <<< BitVec.toNat (nw 7) &&& 160 = 0 by decide) (wp_seqS (wp_neg (show ¬ nw 7 = 5 by decide) (wp_pure ?_)))))
    exact case_bind K ih ht tk hE (.inr rfl) hA hM r1 fun _ _ h => h
  have t16 : tg < 64 := by cases rr <;> decide
  refine wp_pos (show BitVec.toNat (nw tg) < 64 by rw [nw64 (by omega)]; exact t16) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw tg) &&& 160 = 0 from (tag57 t16).2 ⟨h5, h7⟩) (wp_pure ?_)))
  delta run_65
  refine wp_seqS (wp_neg (ne (k := 12) (by decide) h12) (wp_pure ?_))
  delta run_64
  refine wp_seqS (wp_ite (fun _ => wp_pure run0) fun q => wp_pure ?_)
  obtain rfl : tg = 3 := (nw_iff (b := 3) (by omega) (by decide)).1 (Classical.not_not.1 q)
  clear run0 r1 q
  obtain ⟨k, us, rfl⟩ : ∃ k us, Y = .const k us := by cases rr; exact ⟨_, _, rfl⟩
  clear rr
  delta run_63
  refine wp_seqS ?_
  rcases hM.lv with ⟨rfl, rfl⟩ | ⟨x1, i, i0, i1, rfl, -, -, rfl⟩
  · exact wp_pos rfl (wp_pure (case_const0 K ih ht tk hE hA hM))
  · have i32 : i < 2 ^ 64 := by have := (K.hS.ok _ _ hA.inv).2.2.2; omega
    fds K.ctx
    refine wp_neg (fun c => i0 ((nw_iff (b := 0) i32 (by decide)).1 c)) (wp_seqS (cA hA (sc_lv1_wp K.ctx K.hY K.hS ((Rn.clp (by omega) tk.2.2).clu (Rn.tp ⟨by omega, by omega, tk.2.2⟩)) K.hφ hA.dec hM.dx x1 i1) fun s2 g2 r h2 u2 hr => wp_pure ?_))
    obtain ⟨h2, hM⟩ := nxt K ht tk hM h2
    have hM' := hM.repl (x' := r) (F := lf (g.A.inst i) (.const k us)) hr rfl (fun _ h => by simp [lf, Expr.instantiateLevelParams, Expr.fvarLeaves] at h) .rdRefl
    delta run_21
    exact wp_pure (case_const0 K ih ht tk hE h2 hM')

/-- **One round.** -/
theorem round {s : St σ} {e dl want : W} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) :
    wp (run_68 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (RQ p φ N m0 g0 t E e want) X s := by
  by_cases h : ∃ F A, Y = .app F A
  · obtain ⟨F, A, rfl⟩ := h
    exact case_app K ht tk hA hM fun hA hM hn => round0 K ih ht tk hE hA hM hn
  · exact round0 K ih ht tk hE hA hM fun F A c => h ⟨F, A, c⟩

/-- **The loop.** -/
theorem run_lp {C' : List W → St σ → Option W} (hC' : ∀ a b, C' a b = some 1) {s : St σ} {vs : List W} {e want : W} {Q : SR → St σ → Prop} (h : Run p φ N m0 g0 t E e want vs s) (hQ : ∀ vs s', Run p φ N m0 g0 t E e want vs s' → Q (.norm vs) s') :
    wp (PM.while C' (run_68 p.C) vs) Q X s := by
  refine wp_while (Run p φ N m0 g0 t E e want) ?_ h
  rintro _ s1 ⟨g, d, lw, x, top, sp, dl, n, v, I, Y, as, rfl, hA, hM⟩
  refine ⟨1, hC' _ _, fun c => absurd c (by decide), fun _ => ?_⟩
  refine (round K ih ht tk hE (s := s1.dec) (dl := dl) (want := want) hA.dec.sf hM).imp (fun r s' h => ?_) fun _ _ _ h => h
  cases r with
  | norm vs => exact h
  | cont vs => exact h
  | brk vs => exact hQ _ _ h
  | retv w => exact h.elim
end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- **The entry.** -/
theorem run_in (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) {s : St σ} {g : Gs} {e : Nat} {E : Expr} {dl want : W} (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) {Q : W → St σ → Prop}
    (hQ : (143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) → ∀ vs s', Run p φ N s.mem g t E (nw e) want vs s' → wp (run_70 p.C vs) (retQ Q) X s') : wp (Nm.l_sc_run p.C (nw e) dl want) Q X s := by
  have hC := K.hY.dm
  have ht : ssp s.mem = t := hG.ss _ _ hA.r
  have ok := hG.ok
  rw [run_eq]
  delta run
  refine wp_ev (ld_top K hG hA.r) (wp_ev (ld_top K hG hA.r) ?_)
  have e0 : (nw t + 7 &&& 18446744073709551608 : W) = nw t := by
    rw [show (nw t + 7 : W) = nw (t + 7) from nw_add _ _]
    apply nw_eq
    have h7 : (nw (t + 7)).toNat = t + 7 := nw64 (by omega)
    rw [mask8', h7]; omega
  rw [e0]
  split
  · exact wp_throw (K.hY.ex _ _ _ hA.inv (K.hφ.same hA.ffi))
  rename_i q
  have tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616 := by
    have q : ¬ nw 148176367616 < nw t + nw 65536 + nw 64 := q
    rw [nw_add, nw_add, nw_lt (by decide) (by omega)] at q; omega
  have e1 : (nw t + 65536 : W) = nw (t + 65536) := nw_add _ _
  have e2 : (nw (t + 65536) - 4096 : W) = nw (t + 61440) := by rw [show (4096 : W) = nw 4096 from rfl, nw_sub (by omega) (by omega)]; exact congrArg nw (by omega)
  have e3 : (nw t + 16384 : W) = nw (t + 16384) := nw_add _ _
  rw [e1, e2, e3]
  refine ent_wp K hG hA (t' := t + 65536) (by omega) tk.2.2 fun s1 h1 _ => wp_retS (wp_seqS ?_)
  have hop : g.op = op := (hG.op _ _ hA.r).1
  have hr : Rn s.mem g (t + 65536) ⟨fun _ => none, t + 16384, t + 16384⟩ s1.mem g s1.mem g :=
    ⟨h1.r, (fun _ _ h => nomatch h), ⟨by show ssp s.mem ≤ t + 16384; omega, Nat.le_refl _, by show t + 16384 ≤ _; omega⟩, (fun _ _ h => nomatch h), fun _ _ _ _ => rfl, Up.refl _⟩
  exact run_lp K ih ht tk (by rw [hop]; exact hE) (fun _ _ => rfl) ⟨g, ⟨fun _ => none, t + 16384, t + 16384⟩, 0, e, t + 16384, t + 16384, dl, 0, fun _ => default, NM.Inst.id, E, [], rfl, ⟨h1.inv, hr, h1.ffi, h1.clk⟩, Mst.fresh tk he hE.1 .rdRefl LeavesSub.rfl'⟩ (hQ tk)

theorem step_run (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (dl : W) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) :
    wp (Nm.l_sc_run p.C (nw e) dl 0) (Fc p R φ N g E (.rd E ·)) X s :=
  run_in K ih hG hA he hE fun tk _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, e, h1, h2⟩ => by
    rw [e]; exact run_exit K hG hA tk rfl h1 h2

theorem step_runF (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (dl : W) (sn c : Nat) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) (h1 : sn < 2 ^ 27) (h2 : c < 2 ^ 32) (h3 : c + 2 ^ 32 * sn ≠ 0)
    (h4 : c ≠ 0 → ∃ tb, p.env.findTable? (g.A.name sn) = some tb) : wp (Nm.l_sc_run p.C (nw e) dl (nw (c + 2 ^ 32 * sn))) (FcW p R φ N g E sn c) X s :=
  run_in K ih hG hA he hE fun tk _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, e, q1, q2⟩ => by
    rw [e]; exact run_exitF K hG hA tk rfl h1 h2 h3 h4 q1 ⟨q1.r.bs.D, q1.r.bs.A⟩ q2
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_run
#print axioms ConPanqueque.Lift.Sh.step_runF
