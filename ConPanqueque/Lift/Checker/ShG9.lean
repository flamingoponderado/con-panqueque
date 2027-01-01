import ConPanqueque.Lift.Checker.ShG8

/-!
# the group: the type of a projection, lets, an argument

`ins_list`: values put in all at once, as con-leche says it.  `sc_pty`, `sc_lets`, `sc_ca`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem ins_list : ∀ (n : Nat) (v : Nat → Expr) (e : Expr) (d : Nat), Cl v n → ins v n e d = e.instantiateList ((List.range n).map v) d
  | 0, v, e, d, _ => by rw [ins_zero]; exact (Expr.instantiateList_nil e d).symm
  | n + 1, v, e, d, h => by
    have hv : v = NM.Sh.cons (v 0) fun j => v (j + 1) := funext fun j => by cases j <;> rfl
    have ih := ins_list n (fun j => v (j + 1)) e (d + 1) fun j hj => h (j + 1) (by omega)
    rw [List.range_succ_eq_map, List.map_cons, Expr.instantiateList_cons, List.map_map]
    rw [show ((List.range n).map (v ∘ Nat.succ)) = (List.range n).map fun j => v (j + 1) from rfl, ← ih, ins_cons (fun j hj => h (j + 1) (by omega)), ← hv]

theorem argV_list (as : List Expr) : (List.range as.length).map (argV as as.length) = as.reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_reverse]
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem ins_args {as : List Expr} (e : Expr) (h : ∀ a ∈ as, NM.rng a = 0) : ins (argV as as.length) as.length e 0 = e.instantiateList as.reverse := by
  rw [ins_list _ _ _ _ fun j hj => ?_, argV_list]
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact bounded_of_rng (by decide) (Nat.le_of_eq (h _ (List.getElem_mem _)))

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- **A cell that may change is set.** -/
theorem cell_wp (K : Kx p φ X) (hR : Clo R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {c : Nat} (hc : c = 68720001112) {v : W} {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p R φ N s' g → s'.mem (nw c) = v → (∀ j, j < 2 ^ 64 → j ≠ c → s'.mem (nw j) = s.mem (nw j)) → wp k Q X s') : wp (PM.upd (fun x => st64 p.C x (nw c) v) k) Q X s := by
  have hC := K.hY.dm
  have c64 : c < 2 ^ 64 := by omega
  have e : ∀ j, j < 2 ^ 64 → j ≠ c → upd1 s.mem (nw c) v (nw j) = s.mem (nw j) := fun j h1 h2 => upd1_ne _ _ (nw_ne h1 c64 h2)
  have nc : ∀ k, (Par k ∨ k = 68719477760 ∨ (143881404416 ≤ k ∧ k < 148176371712) ∨ (col N0 ≤ k ∧ k < col NE)) → k ≠ c := fun k h q => by
    have c1 : ∀ n, col n = 214748366848 + 16 * n := fun _ => rfl
    rw [c1, c1] at h; unfold Par at h; omega
  exact wp_upd (st64_nw hC (k := c) _ (by omega) (by omega) (by omega)) (hk _ ⟨hA.inv.quiet K.hY.fr hC fun k hk hn => e k hk fun q => hn (by unfold Qt; omega),
    hR _ _ _ _ hA.r (Stq.of_eq hA.inv fun k hk h => e k hk (nc k h)), hA.ffi, hA.clk⟩ (upd1_self _ _ _) e)

/-- **The budget of a match is set.** -/
theorem par_wp (K : Kx p φ X) (hR : Cla R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {c : Nat} (hc : Par c) {v : W} {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p R φ N s' g → (∀ j, j < 2 ^ 64 → j ≠ c → s'.mem (nw j) = s.mem (nw j)) → wp k Q X s') : wp (PM.upd (fun x => st64 p.C x (nw c) v) k) Q X s := by
  have hC := K.hY.dm
  have c64 : c < 2 ^ 64 := by unfold Par at hc; omega
  have e : ∀ j, j < 2 ^ 64 → j ≠ c → upd1 s.mem (nw c) v (nw j) = s.mem (nw j) := fun j h1 h2 => upd1_ne _ _ (nw_ne h1 c64 h2)
  have h := hA.inv.par K.hY.fr hC fun k hk hn => e k hk fun q => hn (q ▸ hc)
  exact wp_upd (st64_nw hC (k := c) _ (by unfold Par at hc; omega) (by unfold Par at hc; omega) (by unfold Par at hc; omega)) (hk _ ⟨h.1, hR _ _ _ _ hA.r h.2, hA.ffi, hA.clk⟩ e)

theorem step_pty (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (S : Name) (i : Nat) (U : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some (.proj S i U)) (sU : Sb op U) :
    wp (Nm.l_sc_pty p.C (nw e) (fw f)) (Ptd p R φ N g t (.proj S i U) f) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hc := hG.cl.cla.clo
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  obtain ⟨Rl, row⟩ := K.hT.row
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨-, i32, a, b, -, p4, p5, a27, rfl, p8, -⟩ := hA.inv.rdProj hC he
  refine wp_ev p4 (wp_ev p5 (wp_retS (cFc hA (fun hc => (ih _ hc).inf R op t hG _ _ b U f hA.dc p8 sU) fun s1 g1 z1 T1 h1 u1 c1 c2 c3 c4 => wp_popS ?_)))
  refine cFc h1 (fun hc => (ih _ hc).whnf R op t hG _ _ z1 T1 h1.dc c1 (sU.sub c4 c3)) fun s2 g2 z2 T2 h2 u2 d1 d2 d3 d4 => wp_popS ?_
  have sT := (sU.sub c4 c3).sub d4 d3
  refine wp_callN h2.clk (fun _ => sc_hd_wp K.hY h2.dec d1) ?_
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  have h2 := h2.dec
  revert h2 hcl; generalize s2.dec = s2; intro hcl h2
  obtain ⟨tg, a', l1, _, r, t1, -, -, -, r1, r2, r3, -⟩ := h2.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun _ => wp_throw (bad h2)) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  generalize hf : T2.getAppFn = F at hh r
  cases r with | const k1 n1 =>
  have u12 := u1.trans u2
  obtain ⟨-, -, a2, _, q3, -, -, a27', e1, -, -⟩ := h2.inv.rdProj hC (u12.D _ _ he)
  obtain rfl : a = a2 := by
    rw [← u12.A.name] at e1; exact K.hT.inj _ _ h2.inv _ _ a27 a27' e1
  refine wp_ev r2 (wp_ev r3 (wp_ev q3 (wp_ite (fun _ => wp_throw (bad h2)) fun q => ?_)))
  obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  obtain ⟨w, hw⟩ := row _ _ h2.inv a' k1
  obtain ⟨fl, f1, f2, -⟩ := hw.fl
  refine wp_ev hw.ix (wp_ev f1 (wp_ite (fun _ => wp_throw (bad h2)) fun q => ?_))
  obtain ⟨tb, htb⟩ := f2 q
  obtain ⟨np32, nf32, _, _, _, -, -, -, t84, -, -, -, t96, -⟩ := hw.tbl tb htb
  refine wp_ev hw.ix (wp_ev t96 (wp_ite (fun _ => wp_throw (bad h2)) fun q => wp_popS ?_))
  have hi : i < tb.numFields := Nat.not_le.1 fun c => q ((nw_le (by omega) (by omega)).2 c)
  have z32 := h2.inv.rows.lt32 d1
  refine wp_sr (fun vs s' => vs = [nw l1, nw a', nw h, nw z2, nw z1, nw i, nw b, nw e, fw f] ∧ At p R φ N s' g2 ∧ T2.getAppArgs.length = tb.numParams) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_callN h2.clk (fun _ => sc_nargs_wp K.hY h2.dec d1) ?_
    rintro _ s3 _ ⟨rfl, n1, m1, h3⟩
    rw [← show s3.mem = s2.mem from m1] at *
    refine wp_ev hw.ix (wp_ev t84 (wp_ite (fun _ => wp_throw (bad h3)) fun q => wp_pure ⟨rfl, h3, (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)⟩))
  clear hcl
  clear h2
  rintro _ s3 ⟨rfl, h3, hna⟩
  have u13 := u12
  have hl1 := n1
  obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h3.inv l1 n1
  obtain ⟨w, hw⟩ := row _ _ h3.inv a' k1
  obtain ⟨-, -, _, ql, o, -, -, -, -, -, t92, tq, -, t100, nf28, hbd⟩ := hw.tbl tb htb
  obtain ⟨lo, -, ln1, ln2, -⟩ := K.hT.ln _ _ h3.inv _ _ tq
  refine wp_ev ll1 (wp_ev hw.ix (wp_ev t92 (wp_ev ln1 (wp_ite (fun _ => wp_throw (bad h3)) fun q => ?_))))
  have hl : (g2.A.lvls l1).length = tb.levelParams.length := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  refine wp_sr (fun vs s' => vs = [nw l1, nw a', nw h, nw z2, nw z1, nw i, nw b, nw e, fw f] ∧ ∃ g3, At p R φ N s' g3 ∧ Up g2 g3 ∧ Der p.env (.guard (tb.entry i) (g2.A.lvls l1))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_callN h3.clk (fun hc => (ih _ hc).guard R op t hG _ _ a' l1 i tb h3.dc k1 htb n1 hi) ?_
    rintro _ s4 _ ⟨g3, h4, u4, gd⟩
    exact wp_pure ⟨rfl, g3, h4.le h3.dec.clk, u4, gd⟩
  clear h3 ll1 hw ln1 t92 t100 hbd
  rintro _ s4 ⟨rfl, g3, h4, u4, gd⟩
  have htb3 : p.env.findTable? (g3.A.name a') = some tb := by rw [u4.A.name]; exact htb
  obtain ⟨w, hw⟩ := row _ _ h4.inv a' k1
  obtain ⟨-, -, _, ql, _, -, -, -, -, -, t92, tq, -⟩ := hw.tbl tb htb3
  refine wp_ev hw.ix (wp_ev t92 (wp_nx hc h4 (K.hS.im X _ g3 ql l1 _ K.hY h4.dec.inv (K.hφ.same h4.dec.ffi) tq (Nat.lt_of_lt_of_le n1 u4.A.nls)) ?_))
  rintro _ s5 g5 h5 u5 ⟨I, rfl, i1, i2⟩
  rw [u4.A.lvls _ n1] at i2
  have htb5 : p.env.findTable? (g5.A.name a') = some tb := by rw [u5.A.name]; exact htb3
  obtain ⟨w, hw⟩ := row _ _ h5.inv a' k1
  obtain ⟨-, -, _, _, o, -, -, -, -, -, -, -, -, t100, nf28, hbd⟩ := hw.tbl tb htb5
  obtain ⟨n, b1, b2, b3, b4, b5⟩ := hbd i hi
  rw [← nw_add] at b1
  refine wp_ev hw.ix (wp_ev t100 (wp_ev b1 (wp_popS (cA h5 (sc_instlv_wp K.ctx K.hY K.hS hG.cl.cla.cls K.hφ h5.dec b3 b2 i1) fun s6 g6 r6 h6 u6 e6 => ?_))))
  obtain ⟨v, v1, v2⟩ := h6.inv.rdG hC e6
  refine wp_ev v1 (wp_ite (fun _ => wp_throw (bad h6)) fun q => ?_)
  rw [v2] at q
  have rl := NM.rng_le (lf (g5.A.inst I) (tb.bodies.getD i default))
  have r65 : NM.rng (lf (g5.A.inst I) (tb.bodies.getD i default)) < 65535 := Nat.lt_of_le_of_ne rl fun c => q (by rw [c]; rfl)
  have rn := rng_of_bd r65 (lf_bd (I := g5.A.inst I) b5)
  have u26 := u4.trans (u5.trans u6)
  refine wp_ev (ld_top K hG h6.r) (wp_popS (args1_wp K hG h6 (u26.D _ _ d1) fun s7 h7 ar7 len7 => ?_))
  have hb := (u12.trans u26).D _ _ p8
  have b32 := h7.inv.rows.lt32 hb
  have h0 := hG.ss _ _ h6.r
  generalize hn : T2.getAppArgs.length = n at *
  have ad : (nw t + nw n <<< (2 : Nat) : W) = nw (t + 4 * n) := by rw [nw_shl (by omega)]; exact nw_add _ _
  show wp (PM.upd (fun x => st32 p.C x (nw t + nw n <<< (2 : Nat)) (nw b)) _) _ _ _
  rw [ad]
  have ne : ∀ j, j < 2 ^ 64 → j ≠ t + 4 * n - (t + 4 * n) % 8 → w32 s7.mem (t + 4 * n) (nw b) (nw j) = s7.mem (nw j) := fun j h1 h2 => w32_ne _ (by omega) h1 h2
  have h8 := Nst.wr (m' := w32 s7.mem (t + 4 * n) (nw b)) (t' := t) K.hY.fr hC (by omega) h7 (fun j h1 h2 h3 => ne j h1 (by omega)) (by
    have h := h7.r.top; unfold ssp at h ⊢; rw [ne 68719477760 (by decide) (by omega)]; exact h) (by omega)
  refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (cell_wp K Nst.clp.cla.clo h8 rfl fun s8 h8 cl e8 => wp_pure ?_)
  obtain ⟨h9, u9⟩ := back_at K hG h6 h8
  have hpa : ∀ a ∈ T2.getAppArgs ++ [U], NM.rng a = 0 ∧ LeavesSub a (.proj (g.A.name a') i U) := fun a ha => by
    have hu : ∀ {E : Expr}, LeavesSub E U → LeavesSub E (.proj (g.A.name a') i U) := fun h l q => by rw [Expr.fvarLeaves]; exact h l q
    rcases List.mem_append.1 ha with q | q
    · exact ⟨(rng_args d4).2 _ q, hu (LeavesSub.trans' (leaves_args _ q) (LeavesSub.trans' d3 c3))⟩
    · obtain rfl := List.mem_singleton.1 q; exact ⟨sU.1, hu LeavesSub.rfl'⟩
  have hlen : (T2.getAppArgs ++ [U]).length = n + 1 := by rw [List.length_append, hn]; rfl
  refine ⟨g6, r6, _, T2.getAppArgs ++ [U], rfl, e6, ?_, by rw [hlen, hna]; exact rn, r65, ⟨tk.1, tk.2.1, by rw [hlen]; omega, fun j hj => ?_⟩, hpa, by rw [hlen, cl]; exact nw_add n 1, by rw [hlen]; omega, ?_, h9, u12.trans u26⟩
  · unfold lf; rw [Expr.hasFvar_instantiateLevelParams]; exact b4
  · rw [hlen] at hj
    obtain ⟨-, -, -, a4⟩ := ar7
    rw [rd_congr (m := w32 s7.mem (t + 4 * n) (nw b)) (by omega) (e8 _ (by omega) (by omega))]
    by_cases c : j = n
    · subst c
      rw [rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt b32]
      rw [hb, List.getElem_append_right (by omega)]; simp
    · rw [rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega), List.getElem_append_left (by omega)]; exact a4 j (by omega)
  · rw [ins_args _ fun a ha => (hpa a ha).1, List.reverse_append]
    have hl' : (g2.A.lvls l1).length = tb.levelParams.length := hl
    have hI : lf (g5.A.inst I) (tb.bodies.getD i default) = (tb.bodies.getD i default).instantiateLevelParams tb.levelParams (g2.A.lvls l1) := by rw [i2]; exact NM.Inst.mk'_inst _ hl'
    rw [hI]
    have n2 : g2.A.name a' = g.A.name a' := by rw [u12.A.name]
    have hfp : p.env.findProj? (g.A.name a') i = some (tb.entry i) := by unfold Env.findProj?; rw [← n2, htb]; exact ite_eq_left hi
    refine .tyProj (us := g2.A.lvls l1) (ps := T2.getAppArgs) ?_ hfp (by rw [hn]; exact hna) hl' gd
    rw [← n2, ← hf, Expr.mkAppN_getApp]; exact .tyRed c2 d2

end

end ConPanqueque.Lift.Sh
