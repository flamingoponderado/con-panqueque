import ConPanqueque.Lift.Checker.ShG10

/-!
# the group: types, by the kind of the term

`sc_inf1`: here all terms but applications (ShG12) and binders (ShG13).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- A term of these kinds is left to the other files. -/
def isAB : Expr → Bool | .app .. | .lam .. | .forallE .. => true | _ => false

theorem lvs0 {e E : Expr} (h : e.hasFvar = false) : LeavesSub e E := by
  intro l q; rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at q; exact nomatch q

/-- A test that fails. -/
macro "sk" h:term : tactic => `(tactic| refine wp_seqS (wp_neg $h (wp_pure ?_)))

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

theorem step_inf1_rest (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) (hab : isAB E = false) :
    wp (Nm.l_sc_inf1 p.C (nw e) (fw f)) (Fc p R φ N g E (.ty f E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have tk := hG.ok
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he
  obtain ⟨Rl, row⟩ := K.hT.row
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, a, b, c, rr, t1, a1, b1, c1, r1, r2, r3, r4⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_retS ?_)
  have hp := K.hT.pr _ _ hA.inv
  have hlit := K.hT.lit _ _ hA.inv
  -- a constant without levels
  have cst : ∀ {k : Nat} {n : Name} {s1 : St σ} {g1 : Gs} {Q : SR → St σ → Prop}, At p R φ N s1 g1 → Up g g1 → k < 2 ^ 27 → g1.A.name k = n → Der p.env (.ty f E (.const n [])) → (∀ w s', Fc p R φ N g E (.ty f E ·) w s' → Q (.retv w) s') →
      wp ((Nm.l_sc_mk p.C 3 (nw k) 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s1 := fun h1 u1 k1 k2 d hq => by
    obtain ⟨ok, -⟩ := K.hS.ok _ _ h1.inv
    refine wp_mk hc h1 (mkConst_wp K.hY K.hS h1.dec.inv (K.hφ.same h1.dec.ffi) k1 ok.nls (by decide)) ?_
    rintro _ s' ⟨g', n, rfl, n1, h2, u2⟩
    refine wp_pure (hq _ _ ⟨g', n, rfl, ⟨_, n1, ?_, lvs0 rfl, rfl⟩, h2, u1.trans u2⟩)
    rw [ok.lvls0, k2]; exact d
  have glob : ∀ {s1 : St σ} {g1 : Gs} {a : Nat} {n : Name}, At p R φ N s1 g1 → (a, n) ∈ prms → a % 8 = 0 → 2 ^ 30 ≤ a → a < 335007449088 → ∃ k, ld64 p.C s1.mem (nw a) = some (nw k) ∧ k < 2 ^ 27 ∧ g1.A.name k = n := fun h1 m a1 a2 a3 => by
    obtain ⟨c, c1, c2, c3⟩ := K.hT.pr _ _ h1.inv _ m
    exact ⟨c, by rw [ld64_nw hC a1 a2 a3, c1], c2, c3⟩
  cases rr with
  | app | lam | pi => exact nomatch hab
  | bvar =>
    have : NM.rng (.bvar a) = min (a + 1) 65535 := rfl
    have := hE.1; omega
  | sort h1 =>
    sk (show ¬ nw 2 = 4 by decide)
    refine wp_neg (show ¬ nw 2 = 14 by decide) ?_
    sk (show ¬ nw 2 = 3 by decide)
    refine wp_seqS (wp_pos (show nw 2 = 2 from rfl) (wp_ev r2 ?_))
    refine wp_nx hc hA (K.hS.lv X _ g 1 a 0 (.succ (g.A.lvl a)) K.hY hA.dec.inv (K.hφ.same hA.dec.ffi) (.inl ⟨rfl, rfl, h1, rfl⟩)) ?_
    rintro _ s1 g1 h1' u1 ⟨j, rfl, j1, j2⟩
    have j3 := (K.hS.ok _ _ h1'.inv).2.1
    refine wp_popS (wp_mk hc h1' (mkSort_wp K.hY K.hS h1'.dec.inv (K.hφ.same h1'.dec.ffi) j1 (by omega)) ?_)
    rintro _ s2 ⟨g2, n, rfl, n1, h2, u2⟩
    refine wp_pure ⟨g2, n, rfl, ⟨_, n1, by rw [j2]; exact .tySort, lvs0 rfl, rfl⟩, h2, u1.trans u2⟩
  | const h1 h2 =>
    sk (show ¬ nw 3 = 4 by decide)
    refine wp_neg (show ¬ nw 3 = 14 by decide) ?_
    refine wp_seqS (wp_pos (show nw 3 = 3 from rfl) ?_)
    obtain ⟨w, hw⟩ := row _ _ hA.inv a h1
    refine wp_ev r2 (wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_)))
    obtain ⟨ci, hci⟩ := kind_none fun c => q (by rw [c]; rfl)
    obtain ⟨x, ty, _, _, x1, x2, x3, x4, x5, -⟩ := hw.gen _ hci
    obtain ⟨l1, l2⟩ := K.hT.ll _ _ hA.inv b h2
    have l28 : ci.toConstantVal.levelParams.length < 2 ^ 32 := by
      obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ hA.inv _ _ x2
      omega
    refine wp_ev r3 (wp_ev l1 (wp_ev hw.ix (wp_ev x3 (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_))))
    have hl : (g.A.lvls b).length = ci.toConstantVal.levelParams.length := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
    refine wp_ev hw.ix (wp_ev x1 (wp_ev r3 (wp_popS (wp_nx hc hA (K.hS.im X _ g x b _ K.hY hA.dec.inv (K.hφ.same hA.dec.ffi) x2 h2) ?_))))
    rintro _ s1 g1 h1' u1 ⟨I, rfl, i1, i2⟩
    obtain ⟨w, hw⟩ := row _ _ h1'.inv a h1
    have hci' : p.env.find? (g1.A.name a) = some ci := by rw [u1.A.name]; exact hci
    obtain ⟨_, ty, _, _, -, -, -, x4, ⟨y1, y2, y3, y4⟩, -⟩ := hw.gen _ hci'
    refine wp_ev hw.ix (wp_ev x4 (wp_popS (cA h1' (sc_instlv_wp K.ctx K.hY K.hS hG.clt K.hφ h1'.dec y2 y1 i1) fun s2 g2 r h2' u2 e2 => ?_)))
    obtain ⟨v, v1, v2⟩ := h2'.inv.rdG hC e2
    refine wp_ev v1 (wp_ite (fun _ => wp_throw (bad h2')) fun q => wp_pure ⟨g2, r, rfl, ⟨_, e2, ?_, lvs0 (by unfold lf; rw [Expr.hasFvar_instantiateLevelParams]; exact y3), ?_⟩, h2', u1.trans u2⟩)
    · rw [i2, show lf (NM.Inst.mk' ci.toConstantVal.levelParams (g.A.lvls b)) ci.toConstantVal.type = _ from NM.Inst.mk'_inst _ hl]
      exact .tyConst hci hl
    · rw [v2] at q
      exact (nw_iff (b := 0) (by have := NM.rng_le (lf (g1.A.inst I) ci.toConstantVal.type); omega) (by decide)).1 (Classical.not_not.1 q)
  | letE =>
    sk (show ¬ nw 7 = 4 by decide)
    refine wp_neg (show ¬ nw 7 = 14 by decide) ?_
    sk (show ¬ nw 7 = 3 by decide)
    sk (show ¬ nw 7 = 2 by decide)
    refine wp_pos (show BitVec.toNat (nw 7) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 7) &&& 96 = 0 by decide) (wp_pure ?_)))
    refine wp_seqS (wp_pos (show nw 7 = 7 from rfl) ?_)
    refine wp_callN hA.clk (fun hc => (ih _ hc).lets R op t hG _ _ e _ f hA.dc he hE) ?_
    rintro _ s1 _ ⟨g1, y, Y, rfl, y1, y2, y3, y4, -, h1, u1⟩
    have h1 := h1.le hA.dec.clk
    exact wp_popS (cFc h1 (fun hc => (ih _ hc).inf R op t hG _ _ y Y f h1.dc y1 (hE.sub y2 y3)) fun s2 g2 r T h2 u2 c1 c2 c3 c4 => wp_pure ⟨g2, r, rfl, ⟨T, c1, y4 _ c2, LeavesSub.trans' c3 y3, c4⟩, h2, u1.trans u2⟩)
  | nat =>
    sk (show ¬ nw 8 = 4 by decide)
    refine wp_neg (show ¬ nw 8 = 14 by decide) ?_
    sk (show ¬ nw 8 = 3 by decide)
    sk (show ¬ nw 8 = 2 by decide)
    refine wp_pos (show BitVec.toNat (nw 8) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 8) &&& 96 = 0 by decide) (wp_pure ?_)))
    sk (show ¬ nw 8 = 7 by decide)
    sk (show ¬ nw 8 = 12 by decide)
    refine wp_neg (show ¬ ((if nw 8 = 8 then 1 else 0) ||| if nw 8 = 9 then 1 else 0 : W) = 0 by decide) (wp_ev (ld64_nw hC (k := 68719476792) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_))
    obtain ⟨k, k1, k2, k3⟩ := glob hA (a := 68719477248) (n := natName) (by decide) (by decide) (by decide) (by decide)
    exact wp_ev k1 (cst hA (Up.refl _) k2 k3 (.tyNat (hlit.1 q)) (by exact fun _ _ h => h))
  | big =>
    sk (show ¬ nw 9 = 4 by decide)
    refine wp_neg (show ¬ nw 9 = 14 by decide) ?_
    sk (show ¬ nw 9 = 3 by decide)
    sk (show ¬ nw 9 = 2 by decide)
    refine wp_pos (show BitVec.toNat (nw 9) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 9) &&& 96 = 0 by decide) (wp_pure ?_)))
    sk (show ¬ nw 9 = 7 by decide)
    sk (show ¬ nw 9 = 12 by decide)
    refine wp_neg (show ¬ ((if nw 9 = 8 then 1 else 0) ||| if nw 9 = 9 then 1 else 0 : W) = 0 by decide) (wp_ev (ld64_nw hC (k := 68719476792) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_))
    obtain ⟨k, k1, k2, k3⟩ := glob hA (a := 68719477248) (n := natName) (by decide) (by decide) (by decide) (by decide)
    exact wp_ev k1 (cst hA (Up.refl _) k2 k3 (.tyNat (hlit.1 q)) (by exact fun _ _ h => h))
  | str =>
    sk (show ¬ nw 10 = 4 by decide)
    refine wp_neg (show ¬ nw 10 = 14 by decide) ?_
    sk (show ¬ nw 10 = 3 by decide)
    sk (show ¬ nw 10 = 2 by decide)
    refine wp_pos (show BitVec.toNat (nw 10) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 10) &&& 96 = 0 by decide) (wp_pure ?_)))
    sk (show ¬ nw 10 = 7 by decide)
    sk (show ¬ nw 10 = 12 by decide)
    refine wp_pos (show ((if nw 10 = 8 then 1 else 0) ||| if nw 10 = 9 then 1 else 0 : W) = 0 by decide) ?_
    refine wp_seqS (wp_pos (show nw 10 = 10 from rfl) (wp_ev (ld64_nw hC (k := 68719476808) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_)))
    refine wp_sr (fun vs s' => vs = [nw 10, nw e, fw f] ∧ ∃ g1, At p R φ N s' g1 ∧ Up g g1 ∧ strTableOk p.env = true) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · exact wp_nx hc hA (K.hT.st X _ g K.hY hA.dec.inv (K.hφ.same hA.dec.ffi)) fun w s1 g1 h1 u1 ok => wp_ite (fun _ => wp_throw (bad h1)) fun q => wp_pure ⟨rfl, g1, h1, u1, ok q⟩
    rintro _ s1 ⟨rfl, g1, h1, u1, ok⟩
    obtain ⟨k, k1, k2, k3⟩ := glob h1 (a := 68719477400) (n := stringName) (by decide) (by decide) (by decide) (by decide)
    exact wp_ev k1 (cst h1 u1 k2 k3 (.tyStr (hlit.2.2 q) ok) (by exact fun _ _ h => h))
  | bytes =>
    sk (show ¬ nw 11 = 4 by decide)
    refine wp_neg (show ¬ nw 11 = 14 by decide) ?_
    sk (show ¬ nw 11 = 3 by decide)
    sk (show ¬ nw 11 = 2 by decide)
    refine wp_pos (show BitVec.toNat (nw 11) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 11) &&& 96 = 0 by decide) (wp_pure ?_)))
    sk (show ¬ nw 11 = 7 by decide)
    sk (show ¬ nw 11 = 12 by decide)
    refine wp_pos (show ((if nw 11 = 8 then 1 else 0) ||| if nw 11 = 9 then 1 else 0 : W) = 0 by decide) ?_
    sk (show ¬ nw 11 = 10 by decide)
    refine wp_seqS (wp_pos (show nw 11 = 11 from rfl) (wp_ev (ld64_nw hC (k := 68719476800) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_)))
    refine wp_sr (fun vs s' => vs = [nw 11, nw e, fw f] ∧ ∃ g1, At p R φ N s' g1 ∧ Up g g1 ∧ byteTableOk p.env = true) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · exact wp_nx hc hA (K.hT.bt X _ g K.hY hA.dec.inv (K.hφ.same hA.dec.ffi)) fun w s1 g1 h1 u1 ok => wp_ite (fun _ => wp_throw (bad h1)) fun q => wp_pure ⟨rfl, g1, h1, u1, ok q⟩
    rintro _ s1 ⟨rfl, g1, h1, u1, ok⟩
    obtain ⟨k, k1, k2, k3⟩ := glob h1 (a := 68719477424) (n := byteArrayName) (by decide) (by decide) (by decide) (by decide)
    exact wp_ev k1 (cst h1 u1 k2 k3 (.tyBytes (hlit.2.1 q) ok) (by exact fun _ _ h => h))
  | @proj sn _ _ U d0 d1 d2 =>
    sk (show ¬ nw 12 = 4 by decide)
    refine wp_neg (show ¬ nw 12 = 14 by decide) ?_
    sk (show ¬ nw 12 = 3 by decide)
    sk (show ¬ nw 12 = 2 by decide)
    refine wp_pos (show BitVec.toNat (nw 12) < 64 by decide) (wp_seqS (wp_pos (show (1 : W) <<< BitVec.toNat (nw 12) &&& 96 = 0 by decide) (wp_pure ?_)))
    sk (show ¬ nw 12 = 7 by decide)
    refine wp_seqS (wp_pos (show nw 12 = 12 from rfl) (wp_ev (ld_top K hG hA.r) (wp_popS ?_)))
    have sU : Sb op U := ⟨hE.1, fun l q => hE.2 l (by rw [Expr.fvarLeaves]; exact q)⟩
    refine wp_callN hA.clk (fun hc => (ih _ hc).pty R op t hG _ _ e _ c U f hA.dc he sU) ?_
    rintro _ s1 _ ⟨g1, n, B, as, rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, h1, u1⟩
    have h1 := h1.le hA.dec.clk
    refine wp_ev (ld64_nw hC (k := 68720001112) (by decide) (by decide) (by decide)) (wp_popS ?_)
    rw [b7]
    refine cA h1 (sc_inst_wp K.ctx K.hY K.hS hG.cl.cla K.hφ h1.dec b1 (b5.arb (Nat.le_refl _)) b4 b3) fun s2 g2 r h2 u2 e2 => wp_pure ⟨g2, r, rfl, ⟨_, e2, b9, fun l q => ?_, ?_⟩, h2, u1.trans u2⟩
    · rcases leaves_ins B 0 q with q | ⟨j, hj, q⟩
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar b2] at q; exact nomatch q
      · unfold argV at q
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at q
        exact (b6 _ (List.getElem_mem _)).2 l q
    · exact Nat.le_zero.1 (rng_ins (argV_cl (fun a h => (b6 a h).1) (Nat.le_refl _)) b4 (by omega)).2
  | fvar d1 d2 =>
    sk (show ¬ nw 14 = 4 by decide)
    refine wp_pos (show nw 14 = 14 from rfl) (wp_ev r3 (wp_pure ⟨g, b, rfl, ⟨_, d1, .tyVar, fun l q => ?_, ?_⟩, hA, Up.refl _⟩))
    · rw [Expr.fvarLeaves]; exact List.mem_cons_of_mem _ q
    · exact (hE.2 (e, _) (by rw [Expr.fvarLeaves]; exact List.mem_cons_self ..)).2

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_inf1_rest
