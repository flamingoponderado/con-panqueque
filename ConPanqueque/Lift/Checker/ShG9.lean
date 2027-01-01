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
  refine wp_ev hw.ix (wp_ev t100 (wp_ev b1 (wp_popS (cA h5 (sc_instlv_wp K.ctx K.hY K.hS hG.clt K.hφ h5.dec b3 b2 i1) fun s6 g6 r6 h6 u6 e6 => ?_))))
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

/-! ## Lets -/

/-- What stands behind `k` lets. -/
def unl : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, e => match unl k e with | some (.letE _ _ b) => some b | _ => none

theorem unl_lt {E : Expr} {i : Nat} : ∀ {n : Nat} {Z : Expr}, unl n E = some Z → i < n → ∃ A v b, unl i E = some (.letE A v b)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, Z, h, hi => by
    have : ∃ A v b, unl n E = some (.letE A v b) := by
      unfold unl at h
      split at h
      · rename_i A v b q; exact ⟨A, v, b, q⟩
      · exact nomatch h
    by_cases c : i = n
    · rw [c]; exact this
    · obtain ⟨A, v, b, q⟩ := this; exact unl_lt q (by omega)

theorem let_rng {A v b : Expr} {k : Nat} (h1 : NM.rng (.letE A v b) ≤ k) (h2 : NM.rng (.letE A v b) < 65535) :
    (NM.rng A ≤ k ∧ NM.rng A < 65535) ∧ (NM.rng v ≤ k ∧ NM.rng v < 65535) ∧ NM.rng b ≤ k + 1 ∧ NM.rng b < 65535 := by
  have e : NM.rng (.letE A v b) = max (max (NM.rng A) (NM.rng v)) (NM.rng b - 1 + NM.rng b / 65535) := rfl
  have := NM.rng_le b
  rw [e] at h1 h2; omega

theorem let_lv {A v b E : Expr} (h : LeavesSub (.letE A v b) E) : LeavesSub A E ∧ LeavesSub v E ∧ LeavesSub b E := by
  refine ⟨fun l q => h l ?_, fun l q => h l ?_, fun l q => h l ?_⟩ <;> rw [Expr.fvarLeaves] <;> simp [q]

/-- The values are parts of `E`. -/
def Vls (E : Expr) (n : Nat) (v : Nat → Expr) : Prop := ∀ j, j < n → NM.rng (v j) = 0 ∧ LeavesSub (v j) E

theorem Vls.sb {op : List Nat} {E : Expr} {n : Nat} {v : Nat → Expr} (h : Vls E n v) (hE : Sb op E) : ∀ j, j < n → Sb op (v j) := fun j hj => hE.sub (h j hj).1 (h j hj).2
theorem Vls.ins {E e : Expr} {n : Nat} {v : Nat → Expr} (h : Vls E n v) (h1 : NM.rng e ≤ n) (h2 : NM.rng e < 65535) (h3 : LeavesSub e E) : NM.rng (ins v n e 0) = 0 ∧ LeavesSub (ins v n e 0) E :=
  ⟨Nat.le_zero.1 (rng_ins (fun j hj => (h j hj).1) h2 (by rw [Nat.zero_add]; exact h1)).2, fun l q => (leaves_ins e 0 q).elim (h3 l) fun ⟨j, hj, q⟩ => (h j hj).2 l q⟩
theorem Vls.cons {E x : Expr} {n : Nat} {v : Nat → Expr} (h : Vls E n v) (hx : NM.rng x = 0 ∧ LeavesSub x E) : Vls E (n + 1) (NM.Sh.cons x v)
  | 0, _ => hx
  | j + 1, hj => h j (by omega)

/-- What is known of `Y` is known of `E`. -/
def Lr (env : Env) (f : Bool) (Y E : Expr) : Prop := (∀ T, Der env (.ty f Y T) → Der env (.ty f E T)) ∧ (f = true → ∀ T, Der env (.chk Y T) → Der env (.chk E T))

/-- After `i` lets. -/
def LtI (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (T b : Nat) (E : Expr) (f : Bool) (n i x : Nat) (s : St σ) : Prop :=
  ∃ g mc gc v Xe, i ≤ n ∧ At p (Nst m0 g0 T [] mc gc) φ N s g ∧ Arb mc gc.D b i v ∧ Vls E i v ∧ g.D x = some Xe ∧ unl i E = some Xe ∧ NM.rng Xe ≤ i ∧ NM.rng Xe < 65535 ∧ LeavesSub Xe E ∧ Lr p.env f (ins v i Xe 0) E

theorem step_lets (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) :
    wp (Nm.l_sc_lets p.C (nw e) (fw f)) (Lts p R φ N g E f) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  refine wp_ev (ld_top K hG hA.r) (wp_retS (wp_sr (fun vs s' => ∃ k x Xe, vs = [nw x, nw k, nw t, nw e, fw f] ∧ At p R φ N s' g ∧ g.D x = some Xe ∧ unl k E = some Xe ∧ x + k ≤ e) _ (by exact fun _ _ h => h) (wp_while (fun vs s' => ∃ k x Xe, vs = [nw x, nw k, nw t, nw e, fw f] ∧ At p R φ N s' g ∧ g.D x = some Xe ∧ unl k E = some Xe ∧ x + k ≤ e) ?_ ⟨0, e, E, rfl, hA, he, rfl, Nat.le_refl _⟩) ?_))
  · rintro _ s1 ⟨k, x, Xe, rfl, h1, x1, x2, x3⟩
    obtain ⟨tg, _, _, c, rr, t1, -, -, -, r1, -, -, r4⟩ := h1.inv.dec hC x1
    refine ⟨if nw tg = 7 then 1 else 0, by show (ld8 _ _ _).bind _ = _; rw [show [nw x, nw k, nw t, nw e, fw f].getD 0 0 = nw x from rfl, r1]; rfl, fun _ => ⟨k, x, Xe, rfl, h1, x1, x2, x3⟩, fun q => ?_⟩
    have q : nw tg = 7 := Classical.byContradiction fun c => q (ite_eq_right c)
    obtain rfl := (tgt t1 (by decide)).1 q
    cases rr with | letE d1 d2 d3 d4 d5 d6 =>
    refine wp_ev r4 (wp_pure ⟨k + 1, c, _, ?_, h1.dec, d3, by unfold unl; rw [x2], by omega⟩)
    show [nw c, nw k + 1, _, _, _] = _
    rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
  rintro _ s1 ⟨n, xn, Xn, rfl, h1, x1, x2, x3⟩
  refine wp_ite (fun _ => wp_throw (bad h1)) fun q => ?_
  have q : ¬ (148176367616 : W) < nw t + nw n <<< (2 : Nat) + 64 := q
  rw [nw_shl (by omega), nw_add, show (64 : W) = nw 64 from rfl, nw_add, show (148176367616 : W) = nw 148176367616 from rfl, nw_lt (by omega) (by omega)] at q
  show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t + (nw n + 2) <<< (2 : Nat) &&& 18446744073709551608)) _) _ _ _
  rw [round8 (by omega) (by omega)]
  generalize hT' : (t + 4 * (n + 2)) / 8 * 8 = T'
  refine ent_wp K hG h1 (by omega) (by omega) fun s2 h2 _ => wp_popS ?_
  have hop := (hG.op _ _ h1.r).1
  have hss := hG.ss _ _ h1.r
  have hG' : ∀ {mc gc}, Cg (Nst s1.mem g T' [] mc gc) op T' := fun {mc gc} => by rw [← hop, ← List.append_nil g.op]; exact Nst.cg ⟨by omega, by omega, by omega⟩
  refine wp_sr (fun vs s' => ∃ x, vs = [nw n, nw x, nw n, nw t, nw e, fw f] ∧ LtI p φ N s1.mem g T' t E f n n x s') _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ i x, vs = [nw i, nw x, nw n, nw t, nw e, fw f] ∧ LtI p φ N s1.mem g T' t E f n i x s') ?_ ⟨0, e, rfl, g, s2.mem, g, fun _ => default, E, Nat.zero_le _, h2, ⟨by omega, by omega, by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun j hj => absurd hj (Nat.not_lt_zero _), he, rfl, Nat.le_of_eq hE.1, by rw [hE.1]; decide, LeavesSub.rfl', by
      rw [ins_zero]; exact ⟨fun _ h => h, fun _ _ h => h⟩⟩) ?_
  · rintro _ s3 ⟨i, x, rfl, g3, mc, gc, v, Xe, i1, h3, ar, sv, x4, x5, x6, x7, x8, x9⟩
    refine ⟨if nw i < nw n then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw i < nw n := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : i = n := by omega
      exact ⟨x, rfl, g3, mc, gc, v, Xe, i1, h3, ar, sv, x4, x5, x6, x7, x8, x9⟩
    have hi : i < n := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have h3 := h3.dec
    revert h3; generalize s3.dec = s3; intro h3
    obtain ⟨A, V, B, x5'⟩ := unl_lt x2 hi
    obtain rfl : Xe = .letE A V B := Option.some.inj (x5.symm.trans x5')
    obtain ⟨-, a, b, c, r2, r3, r4, d1, d2, d3, -⟩ := h3.inv.rdLet hC x4
    obtain ⟨⟨bA1, bA2⟩, ⟨bV1, bV2⟩, bB1, bB2⟩ := let_rng x6 x7
    obtain ⟨lA, lV, lB⟩ := let_lv x8
    have vV := sv.ins bV1 bV2 lV
    have vA := sv.ins bA1 bA2 lA
    refine wp_ev r3 (cA h3 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h3.dec d2 (h3.dec.r.arb ar (by omega) (by omega)) bV2 bV1) fun s4 g4 v' h4 u4 e4 => wp_popS ?_)
    refine wp_sr (fun vs s' => vs = [nw v', nw i, nw x, nw n, nw t, nw e, fw f] ∧ ∃ g5, At p (Nst s1.mem g T' [] mc gc) φ N s' g5 ∧ Up g4 g5 ∧ (f = true → (∃ u, Der p.env (.ty true (ins v i A 0) (.sort u))) ∧ Der p.env (.chk (ins v i V 0) (ins v i A 0)))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · cases f with
      | false => exact wp_pos rfl (wp_pure ⟨rfl, g4, h4, Up.refl _, fun h => nomatch h⟩)
      | true =>
        obtain ⟨-, a, _, _, r2, -, -, d1, -⟩ := h4.inv.rdLet hC (u4.D _ _ x4)
        refine wp_neg (show ¬ (fw true = 0) by decide) (wp_ev r2 (cA h4 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h4.dec d1 (h4.dec.r.arb ar (by omega) (by omega)) bA2 bA1) fun s5 g5 a' h5 u5 e5 => wp_popS ?_))
        refine wp_sr (fun vs s' => vs = [nw a', nw v', nw i, nw x, nw n, nw t, nw e, fw true] ∧ ∃ g6, At p (Nst s1.mem g T' [] mc gc) φ N s' g6 ∧ Up g5 g6 ∧ ∃ u, Der p.env (.ty true (ins v i A 0) (.sort u))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
        · exact cSrt h5 (fun hc => (ih _ hc).sort _ _ _ hG' _ _ a' _ true h5.dc e5 (hE.sub vA.1 vA.2)) fun l s6 g6 h6 u6 l1 l2 => wp_pure ⟨rfl, g6, h6, u6, _, l2⟩
        rintro _ s6 ⟨rfl, g6, h6, u6, ty⟩
        exact cBo h6 (fun hc => (ih _ hc).chk _ _ _ hG' _ _ v' a' _ _ h6.dc ((u5.trans u6).D _ _ e4) (u6.D _ _ e5) (hE.sub vV.1 vV.2) (hE.sub vA.1 vA.2)) fun w s7 g7 h7 u7 ok => wp_ite (fun _ => wp_throw (bad h7)) fun q => wp_pure ⟨rfl, g7, h7, (u5.trans u6).trans u7, fun _ => ⟨ty, ok q⟩⟩
    clear h4 h3
    rintro _ s5 ⟨rfl, g5, h5, u5, ok⟩
    refine push_wp K (by rw [hss]; omega) h5 ar (by omega) (by rw [hss]; exact Nat.le_refl _) (by omega) (by omega) (by omega) (u5.D _ _ e4) (by rw [show [nw v', nw i, nw x, nw n, nw t, nw e, fw f].getD 1 0 = nw i from rfl, nw_shl (by omega)]; exact nw_add _ _) fun s6 h6 ar6 => ?_
    obtain ⟨-, _, _, c, -, -, r4, -, -, d3, -⟩ := h6.inv.rdLet hC ((u4.trans u5).D _ _ x4)
    refine wp_ev r4 (wp_pure ⟨i + 1, c, ?_, g5, s6.mem, g5, _, B, hi, h6, ar6, sv.cons vV, d3, by unfold unl; rw [x5], bB1, bB2, lB, ?_, ?_⟩)
    · show [nw i + 1, _, _, _, _, _] = _
      rw [show (nw i + 1 : W) = nw (i + 1) from nw_add i 1]
    · intro T h
      rw [← ins_cons (Sb.cl (sv.sb hE))] at h
      refine x9.1 T ?_
      by_cases c : f = true
      · obtain ⟨⟨u, a1⟩, a2⟩ := ok c; exact .tyLet (fun _ => a1) (fun _ => a2) h
      · exact .tyLet (u := .zero) (fun h => absurd h c) (fun h => absurd h c) h
    · intro c T h
      rw [← ins_cons (Sb.cl (sv.sb hE))] at h
      obtain ⟨⟨u, a1⟩, a2⟩ := ok c; exact x9.2 c T (.chkLet a1 a2 h)
  rintro _ s3 ⟨x, rfl, g3, mc, gc, v, Xe, i1, h3, ar, sv, x4, x5, x6, x7, x8, x9⟩
  refine wp_sr (fun vs s' => ∃ r g4, vs = [nw n, nw r, nw n, nw t, nw e, fw f] ∧ At p (Nst s1.mem g T' [] mc gc) φ N s' g4 ∧ g4.D r = some (ins v n Xe 0)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · exact cA h3 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h3.dec x4 (h3.dec.r.arb ar (by omega) (by omega)) x7 x6) fun s4 g4 r h4 u4 e4 => wp_pure ⟨r, g4, rfl, h4, e4⟩
  rintro _ s4 ⟨r, g4, rfl, h4, e4⟩
  have vX := sv.ins x6 x7 x8
  exact out_wp K hG h1 h4 fun s5 h5 u5 => wp_pure ⟨g4, r, _, rfl, e4, vX.1, vX.2, x9.1, x9.2, h5, u5⟩

/-! ## An argument -/

/-- An instance, or none. -/
def Ins0 (g : Gs) (i d : Nat) (I : NM.Inst) : Prop := i = 0 ∧ I = NM.Inst.id ∨ i ≠ 0 ∧ d < N1 ∧ i < g.A.nin ∧ I = g.A.inst i

theorem Ins0.up {g g' : Gs} {i d : Nat} {I : NM.Inst} (h : Ins0 g i d I) (u : Up g g') : Ins0 g' i d I :=
  h.imp id fun ⟨a, b, c, e⟩ => ⟨a, b, Nat.lt_of_lt_of_le c u.A.nin, by rw [u.A.inst i c]; exact e⟩

theorem instl0_wp (K : Kx p φ X) (hR : Clp R) (hs : ∀ m g, R m g → Tp m) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e n b i : Nat} {E : Expr} {v : Nat → Expr} {I : NM.Inst} (he : g.D e = some E) (hv : Arb s.mem g.D b n v)
    (h1 : NM.rng E < 65535) (h2 : NM.rng E ≤ n) (hi : Ins0 g i e I) (ht : i ≠ 0 → b + 4 * n ≤ ssp s.mem) : wp (Nm.l_sc_instl p.C (nw e) (nw b) (nw n) (nw i)) (Ans p R φ N g (inl I v n E 0)) X s := by
  rcases hi with ⟨rfl, rfl⟩ | ⟨i0, a, b, rfl⟩
  · rw [inl_id]
    have h0 : nw 0 = 0 := rfl
    revert h0; generalize nw 0 = z; intro h0
    show wp (if z = 0 then _ else _) _ _ _
    fds K.ctx
    exact wp_ite (fun _ => wp_retS (wp_callN hA.clk (fun _ => sc_inst_wp K.ctx K.hY K.hS hR.cla K.hφ hA.dec he hv h1 h2) fun w s' _ h' => wp_pure h')) fun c => absurd h0 c
  · exact sc_instl_wp K.ctx K.hY K.hS hR hs K.hφ hA he a hv (ht i0) h1 h2 b

theorem step_ca (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a d b n i : Nat) (A B : Expr) (v : Nat → Expr) (I : NM.Inst) (hA : At p R φ N s g) (ha : g.D a = some A) (sA : Sb op A) (hd : g.D d = some B)
    (hv : ∀ m g', R m g' → Arb m g'.D b n v) (sv : ∀ j, j < n → Sb op (v j)) (b1 : NM.rng B ≤ n) (b2 : NM.rng B < 65535) (b3 : ∀ l ∈ B.fvarLeaves, l.1 ∈ op ∧ NM.rng l.2 = 0) (hi : i = 0 ∧ I = NM.Inst.id ∨ i ≠ 0 ∧ d < N1 ∧ i < g.A.nin ∧ I = g.A.inst i) (ht : i ≠ 0 → b + 4 * n ≤ t) :
    wp (Nm.l_sc_ca p.C (nw a) (nw d) (nw b) (nw n) (nw i)) (fun _ s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ Der p.env (.chk A (inl I v n B 0))) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla
  have hi : Ins0 g i d I := hi
  have top : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → i ≠ 0 → b + 4 * n ≤ ssp s'.mem := fun h q => by rw [hG.ss _ _ h.r]; exact ht q
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have a32 := hA.inv.rows.lt32 ha
  have i32 : i < 2 ^ 64 := by
    rcases hi with ⟨rfl, -⟩ | ⟨-, -, c, -⟩
    · decide
    · obtain ⟨-, -, -, c3⟩ := K.hS.ok _ _ hA.inv; omega
  have sD : Sb op (inl I v n B 0) := by
    rcases hi with ⟨-, rfl⟩ | ⟨-, c, -⟩
    · rw [inl_id]; exact Bd.ins ⟨b1, b2, b3⟩ sv
    · exact (Bd.lf' _ (Bool.eq_false_iff.2 fun q => absurd ((hA.inv.rows.fv _ _ hd).2 q) (by have n1 : N1 = 2281701376 := rfl; have n3 : N3 = 2290089984 := rfl; omega)) b1 b2).ins sv
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, _, _, _, -, -, -, -, -, r1, -⟩ := hA.inv.dec hC ha
  refine wp_ev r1 (wp_retS (wp_sr (fun vs s' => vs = [nw a, nw d, nw b, nw n, nw i] ∧ ∃ g1, At p R φ N s' g1 ∧ Up g g1) _ (by exact fun _ _ h => h) ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, g, hA, Up.refl _⟩
    have w1 := (hA.inv.cw hC ha (m' := s.mem)).1.1
    refine wp_ev w1 (wp_ev w1 (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, g, hA, Up.refl _⟩))
    refine cA hA (instl0_wp K hG.cl hG.tp hA.dec hd (hv _ _ hA.dec.r) b2 b1 hi (top hA.dec)) fun s1 g1 r h1 u1 e1 => wp_popS ?_
    exact cBo h1 (fun hc => (ih _ hc).chk R op t hG _ _ a r A _ h1.dc (u1.D _ _ ha) e1 sA sD) fun w s2 g2 h2 u2 ok => wp_ite (fun _ => wp_throw (bad h2)) fun q => wp_pure ⟨g2, h2, u1.trans u2, ok q⟩
  rintro _ s1 ⟨rfl, g1, h1, u1⟩
  refine cFc h1 (fun hc => (ih _ hc).inf R op t hG _ _ a A true h1.dc (u1.D _ _ ha) sA) fun s2 g2 ta T h2 u2 c1 c2 c3 c4 => ?_
  have u12 := u1.trans u2
  refine par_wp K hc h2 (c := 68720001056) (by unfold Par; omega) fun s3 h3 _ => wp_popS ?_
  refine wp_sr (fun vs s' => vs = [nw ta, nw a, nw d, nw b, nw n, nw i] ∧ ∃ g3, At p R φ N s' g3 ∧ Up g2 g3) _ (by exact fun _ _ h => h) (wp_popS (wp_sr (fun vs s' => ∃ w, vs = [w, nw ta, nw a, nw d, nw b, nw n, nw i] ∧ ∃ g3, At p R φ N s' g3 ∧ Up g2 g3 ∧ (w ≠ 0 → T = inl I v n B 0)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_)) ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · obtain rfl : i = 0 := (nw_iff (b := 0) i32 (by decide)).1 q
      have hI : I = NM.Inst.id := hi.elim (fun h => h.2) fun h => absurd rfl h.1
      exact cBo (P := T = ins v n B 0) h3 (fun _ => (sc_dm_wp K.ctx K.hY hc.cls hv _ _ _ d ta 0 B T h3.dc (u12.D _ _ hd) c1 (by decide))) fun w s4 g4 h4 u4 ok => wp_pure ⟨w, rfl, g4, h4, u4, fun q => by rw [hI, inl_id]; exact ok q⟩
    · have q : i ≠ 0 := fun c => q (by rw [c]; rfl)
      have hI : d < N1 ∧ i < g.A.nin ∧ I = g.A.inst i := hi.elim (fun h => absurd h.1 q) fun h => h.2
      -- the class also says that the instance is known
      have hR' : ClT SBd fun m g' => R m g' ∧ g.A.Ext g'.A := ⟨fun m m' g1 g2 h1 h2 _ => ⟨hG.cl m m' g1 g2 h1.1 h2, h1.2.trans h2.A⟩, fun m g' h => hG.tp m g' h.1⟩
      exact (cBo (P := T = inl I v n B 0) (R := fun m g' => R m g' ∧ g.A.Ext g'.A) ⟨h3.inv, ⟨h3.r, u12.A⟩, h3.ffi, h3.clk⟩ (fun _ => (sc_dml_wp K.ctx K.hY K.hS K.hφ hR' (fun m g' h => hv m g' h.1) (fun m g' h => ⟨Nat.lt_of_lt_of_le hI.2.1 h.2.nin, by rw [hI.2.2]; exact h.2.inst i hI.2.1⟩) _ _ _ d ta 0 B T ⟨h3.inv, ⟨h3.r, u12.A⟩, h3.ffi, Nat.le_refl _⟩ (u12.D _ _ hd) c1 hI.1 (by decide))) fun w s4 g4 h4 u4 ok => wp_pure ⟨w, rfl, g4, ⟨h4.inv, h4.r.1, h4.ffi, h4.clk⟩, u4, ok⟩)
  · rintro _ s4 ⟨w, rfl, g4, h4, u4, ok⟩
    refine wp_ite (fun _ => wp_pure ⟨rfl, g4, h4, u4⟩) fun q => wp_pure ⟨g4, h4, u12.trans u4, ?_⟩
    rw [← ok q]; exact .chkOf c2 .cvRefl
  rintro _ s4 ⟨rfl, g4, h4, u4⟩
  have u14 := u12.trans u4
  refine cA h4 (instl0_wp K hG.cl hG.tp h4.dec (u14.D _ _ hd) (hv _ _ h4.dec.r) b2 b1 (hi.up u14) (top h4.dec)) fun s5 g5 r h5 u5 e5 => wp_ite (fun q => wp_pure ⟨g5, h5, u14.trans u5, ?_⟩) fun _ => wp_popS ?_
  · have c5 := (u4.trans u5).D _ _ c1
    have : r = ta := (nw_iff (by have := h5.inv.rows.lt32 e5; omega) (by have := h5.inv.rows.lt32 c5; omega)).1 q
    rw [this] at e5
    rw [← Option.some.inj (c5.symm.trans e5)]; exact .chkOf c2 .cvRefl
  refine wp_sr (fun vs s' => vs = [nw r, nw ta, nw a, nw d, nw b, nw n, nw i] ∧ ∃ g6, At p R φ N s' g6 ∧ Up g5 g6 ∧ Der p.env (.cv T (inl I v n B 0))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · exact cBo h5 (fun hc => (ih _ hc).eq R op t hG _ _ ta r T _ h5.dc ((u4.trans u5).D _ _ c1) e5 (sA.sub c4 c3) sD) fun w s6 g6 h6 u6 ok => wp_ite (fun _ => wp_throw (bad h6)) fun q => wp_pure ⟨rfl, g6, h6, u6, ok q⟩
  rintro _ s6 ⟨rfl, g6, h6, u6, ok⟩
  exact wp_pure ⟨g6, h6, (u14.trans u5).trans u6, .chkOf c2 ok⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_pty
#print axioms ConPanqueque.Lift.Sh.step_lets
#print axioms ConPanqueque.Lift.Sh.step_ca
