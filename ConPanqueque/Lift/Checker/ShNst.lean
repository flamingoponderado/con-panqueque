import ConPanqueque.Lift.Checker.ShTb

/-!
# calls with something on the scratch stack

**`Nst`**: the steps from the state (`m0`, `g0`) in which a function began, now that the top of the scratch stack is `t`, the variables `vs` are open, and
what stands on the stack is as it was at (`mc`, `gc`).  `Nst.cg`: the group may be called there.  `Nst.ent`, `Nst.wr`: in, and on; `open_wp`, `close_wp`; `Nst.out`: back.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

structure Nst (m0 : W → W) (g0 : Gs) (t : Nat) (vs : List Nat) (mc : W → W) (gc : Gs) (m : W → W) (g : Gs) : Prop where
  D : Le g0.D g.D
  A : g0.A.Ext g.A
  gn : g0.gn ≤ g.gn
  wk : ∀ x, x ≤ g0.gn → g.wk x = g0.wk x
  op : g.op = g0.op ++ vs
  ops : OpnS m g.op
  fv : ∀ n ∈ g.op, ∃ T, g.D n = some (.fvar n T)
  top : ssp m = t
  le : ssp m0 ≤ t
  ss : ∀ k, 143881404416 ≤ k → k < ssp m0 → k < 148176371712 → m (nw k) = m0 (nw k)
  ct : ∀ k, 143881404416 ≤ k → k < t → k < 148176371712 → m (nw k) = mc (nw k)
  up : Up gc g

section
variable {m0 mc m m' : W → W} {g0 gc g g' : Gs} {t : Nat} {vs : List Nat}

theorem ssp_eq (h : Stp m m' g g') : ssp m' = ssp m := by unfold ssp; rw [h.top]

theorem Nst.clp : Clp (Nst m0 g0 t vs mc gc) := fun m m' g g' h h' =>
  ⟨h.D.trans h'.D, h.A.trans h'.A, Nat.le_trans h.gn h'.gn, fun x hx => (h'.wk x (Nat.le_trans hx h.gn)).trans (h.wk x hx), h'.op.trans h.op,
    fun i n hi => by
      rw [h'.op] at hi
      obtain ⟨T, hT⟩ := h.fv n (List.mem_of_getElem? hi)
      rw [h'.pl n T hT]; exact h.ops i n hi,
    fun n hn => by rw [h'.op] at hn; obtain ⟨T, hT⟩ := h.fv n hn; exact ⟨T, h'.D _ _ hT⟩,
    (ssp_eq h').trans h.top, h.le,
    fun k h1 h2 h3 => (h'.ss k h1 (by rw [h.top]; have := h.le; omega) h3).trans (h.ss k h1 h2 h3),
    fun k h1 h2 h3 => (h'.ss k h1 (by rw [h.top]; exact h2) h3).trans (h.ct k h1 h2 h3), h.up.trans h'.up⟩

theorem Nst.cg (ht : t % 8 = 0 ∧ 143881404416 ≤ t ∧ t ≤ 148176367616) : Cg (Nst m0 g0 t vs mc gc) (g0.op ++ vs) t :=
  ⟨Nst.clp, fun _ _ h => ⟨h.op, by rw [← h.op]; exact h.ops⟩, fun _ _ h => h.top, ht⟩

theorem rd_of {k : Nat} (hk : k < 2 ^ 64) (h : ∀ j, j = k - k % 8 → m' (nw j) = m (nw j)) (h4 : k % 4 = 0) : rd m' k = rd m k := rd_congr h4 (h _ rfl)

theorem Nst.arb {b n : Nat} {v : Nat → Expr} (h : Nst m0 g0 t vs mc gc m g) (hv : Arb mc gc.D b n v) (hb : b + 4 * n ≤ t) (ht : t % 8 = 0) : Arb m g.D b n v := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨h1, h2, h3, fun j hj => ?_⟩
  rw [rd_of (m := mc) (by omega) (fun i hi => h.ct i (by omega) (by omega) (by omega)) (by omega)]; exact h.up.D _ _ (h4 j hj)

theorem Nst.args {b : Nat} {as : List Expr} (h : Nst m0 g0 t vs mc gc m g) (hv : Args mc gc.D b as) (hb : b + 4 * as.length ≤ t) (ht : t % 8 = 0) : Args m g.D b as := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨h1, h2, h3, fun j hj => ?_⟩
  rw [rd_of (m := mc) (by omega) (fun i hi => h.ct i (by omega) (by omega) (by omega)) (by omega)]; exact h.up.D _ _ (h4 j hj)
end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op vs : List Nat} {t : Nat} {m0 mc : W → W} {g0 gc : Gs}

theorem OpnS.qt {m m' : W → W} {g : Gs} (hi : Inv p m g) (h : OpnS m g.op) (e : ∀ k, k < 2 ^ 64 → ¬ Qt k → m' (nw k) = m (nw k)) : OpnS m' g.op := fun i n hn => by
  obtain ⟨-, T, hT⟩ := hi.opn.at_ i n hn
  have hr := hi.rows.Rng hT; unfold Rng at hr
  rw [rd_of (m := m) (by unfold col; omega) (fun j hj => e j (by unfold col at hj; omega) (by unfold col at hj; unfold Qt; omega)) (by unfold col; omega)]; exact h i n hn

/-- **Something is put on the stack.** -/
theorem Nst.ent (hP : Fr p.P) (hC : Dm p.C) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) {m' : W → W} {t' : Nat} (e : ∀ k, k < 2 ^ 64 → k ≠ 68719477760 → ¬ (t ≤ k ∧ k < 148176371712) → m' (nw k) = s.mem (nw k)) (e' : ssp m' = t') (ht : t ≤ t') :
    At p (Nst s.mem g t' [] m' g) φ N { s with mem := m' } g := by
  have h0 := hG.ok
  have eq : ∀ k, k < 2 ^ 64 → ¬ Qt k → m' (nw k) = s.mem (nw k) := fun k hk hn => e k hk (fun c => hn (by unfold Qt; omega)) fun c => hn (by unfold Qt; omega)
  obtain ⟨o1, o2⟩ := hG.op _ _ hA.r
  refine ⟨hA.inv.quiet hP hC eq, ⟨Le.refl _, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, (List.append_nil _).symm, OpnS.qt hA.inv (by rw [o1]; exact o2) eq, fun n hn => ?_, e', by rw [hG.ss _ _ hA.r]; exact ht, fun k h1 h2 h3 => ?_, fun _ _ _ _ => rfl, Up.refl _⟩, hA.ffi, hA.clk⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hn; exact (hA.inv.opn.at_ i n hi).2
  · rw [hG.ss _ _ hA.r] at h2; exact e k (by omega) (by omega) (by omega)

/-- **Something more is put there**, or written, or taken away. -/
theorem Nst.wr (hP : Fr p.P) (hC : Dm p.C) (h0 : 143881404416 ≤ ssp m0) {s : St σ} {g : Gs} (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {m' : W → W} {t' : Nat} (e : ∀ k, k < 2 ^ 64 → k ≠ 68719477760 → ¬ (ssp m0 ≤ k ∧ k < 148176371712) → m' (nw k) = s.mem (nw k)) (e' : ssp m' = t') (ht : ssp m0 ≤ t') :
    At p (Nst m0 g0 t' vs m' g) φ N { s with mem := m' } g := by
  have eq : ∀ k, k < 2 ^ 64 → ¬ Qt k → m' (nw k) = s.mem (nw k) := fun k hk hn => e k hk (fun c => hn (by unfold Qt; omega)) fun c => hn (by unfold Qt; omega)
  have r := hA.r
  exact ⟨hA.inv.quiet hP hC eq, ⟨r.D, r.A, r.gn, r.wk, r.op, OpnS.qt hA.inv r.ops eq, r.fv, e', ht, fun k h1 h2 h3 => (e k (by omega) (by omega) (by omega)).trans (r.ss k h1 h2 h3), fun _ _ _ _ => rfl, Up.refl _⟩, hA.ffi, hA.clk⟩

/-- **All is taken away.** -/
theorem Nst.out (hP : Fr p.P) (hC : Dm p.C) (hG : Cg R op t) {s0 s : St σ} {g : Gs} (h0 : At p R φ N s0 g0) {t' : Nat} (hA : At p (Nst s0.mem g0 t' [] mc gc) φ N s g) :
    At p R φ N { s with mem := upd1 s.mem (nw 68719477760) (s0.mem (nw 68719477760)) } g ∧ Up g0 g := by
  have ev : ∀ k, k < 2 ^ 64 → k ≠ 68719477760 → upd1 s.mem (nw 68719477760) (s0.mem (nw 68719477760)) (nw k) = s.mem (nw k) := fun k h1 h2 => upd1_ne _ _ (nw_ne h1 (by decide) h2)
  have eq : ∀ k, k < 2 ^ 64 → ¬ Qt k → upd1 s.mem (nw 68719477760) (s0.mem (nw 68719477760)) (nw k) = s.mem (nw k) := fun k hk hn => ev k hk fun c => hn (by unfold Qt; omega)
  have r := hA.r
  obtain ⟨o1, o2⟩ := hG.op _ _ h0.r
  have hi := hA.inv.quiet hP hC eq
  have o3 := OpnS.qt hA.inv r.ops eq
  have hop : g.op = g0.op := by rw [r.op, List.append_nil]
  refine ⟨⟨hi, hG.cl _ _ _ _ h0.r ⟨r.D, r.A, r.gn, r.wk, hop, fun n T hn => ?_, (by show upd1 s.mem (nw 68719477760) (s0.mem (nw 68719477760)) (nw 68719477760) = _; rw [upd1_self]), fun k h1 h2 h3 => (ev k (by omega) (by omega)).trans (r.ss k h1 h2 h3)⟩, hA.ffi, hA.clk⟩, ⟨r.D, r.A⟩⟩
  rw [← o1] at o2
  by_cases c : n ∈ g0.op
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem c
    rw [o2 i n hi]; exact o3 i n (by rw [hop]; exact hi)
  · have z : ∀ {m : W → W} {g1 : Gs}, Inv p m g1 → g1.op = g0.op → g1.D n = some (.fvar n T) → rd m (col n + 4) = 0 := fun h1 h2 h3 =>
      Classical.byContradiction fun q => c (by rw [← h2]; exact List.mem_of_getElem? (h1.opn.say n T h3 q))
    rw [z h0.inv rfl hn, z hi hop (r.D _ _ hn)]

/-- **A variable is opened.** -/
theorem open_wp (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {d : Nat} {A : Expr} (hd : g.D d = some A) {k : W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ v s' g', At p (Nst m0 g0 t (vs ++ [v]) mc gc) φ N s' g' → Up g g' → g'.D v = some (.fvar v A) → v ∉ g0.op ++ vs → Expr.WScoped v A → wp (k (nw v)) Q X s') : wp (PM.call (Nm.l_sc_open p.C (nw d)) k PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => sc_open_wp hY hS hφ ⟨hA.dec.inv, Stq.refl _ _, hA.dec.ffi, hA.dec.clk⟩ hd) ?_
  rintro _ s' hc ⟨g', v, rfl, h1, h2, h3, h4⟩
  have r := hA.r
  obtain ⟨h4, h5⟩ := h4 r.ops
  have q := h2.r
  refine hk v s' g' ⟨h2.inv, ⟨r.D.trans q.D, r.A.trans q.A, by rw [q.gn']; exact r.gn, fun x hx => by rw [q.wk']; exact r.wk x hx, by rw [h3, r.op, List.append_assoc], h4, fun n hn => ?_, by unfold ssp; rw [q.top]; exact r.top, r.le, fun k h1 h2 h3 => (q.all k h1 h3).trans (r.ss k h1 h2 h3), fun k h1 h2 h3 => (q.all k h1 h3).trans (r.ct k h1 h2 h3), r.up.trans ⟨q.D, q.A⟩⟩, h2.ffi, hc⟩ ⟨q.D, q.A⟩ h1 (by rw [← r.op]; exact h5) (h2.inv.rows.var_ws h1).2
  rw [h3] at hn
  rcases List.mem_append.1 hn with c | c
  · obtain ⟨T, hT⟩ := r.fv n c; exact ⟨T, q.D _ _ hT⟩
  · obtain rfl := List.mem_singleton.1 c; exact ⟨A, h1⟩

/-- **All variables that were opened are closed.** -/
theorem close_wp (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {n : Nat} (hn : n = vs.length) {k : W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ w s' g', At p (Nst m0 g0 t [] mc gc) φ N s' g' → Up g g' → wp (k w) Q X s') : wp (PM.call (Nm.l_sc_close p.C (nw n)) k PM.throw) Q X s := by
  have r := hA.r
  have hl : n ≤ g.op.length := by rw [r.op, List.length_append]; omega
  refine wp_callN hA.clk (fun _ => sc_close_wp hY hS hφ hA.dec.inv hA.dec.ffi hA.dec.clk hl) ?_
  rintro w s' hc ⟨g', h1, h2, h3⟩
  have e0 : g.op.length - n = g0.op.length := by rw [r.op, List.length_append]; omega
  have q := h1.r
  have h2 : g'.op = g0.op := by rw [h2, e0, r.op, List.take_left]
  have fv0 : ∀ n ∈ g0.op, ∃ T, g.D n = some (.fvar n T) := fun n hn => r.fv n (by rw [r.op]; exact List.mem_append_left _ hn)
  refine hk w s' g' ⟨h1.inv, ⟨r.D.trans q.D, r.A.trans q.A, by rw [q.gn']; exact r.gn, fun x hx => by rw [q.wk']; exact r.wk x hx, by rw [h2, List.append_nil], fun i v hv => ?_, fun n hn => ?_, by unfold ssp; rw [q.top]; exact r.top, r.le, fun k h1 h2 h3 => (q.all k h1 h3).trans (r.ss k h1 h2 h3), fun k h1 h2 h3 => (q.all k h1 h3).trans (r.ct k h1 h2 h3), r.up.trans ⟨q.D, q.A⟩⟩, h1.ffi, hc⟩ ⟨q.D, q.A⟩
  · rw [h2] at hv
    have hv' : g.op[i]? = some v := by rw [r.op, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv
    obtain ⟨T, hT⟩ := r.fv v (List.mem_of_getElem? hv')
    rw [h3 v T hT, ite_eq_right ?_]; exact r.ops i v hv'
    intro c
    rw [e0, r.op, List.drop_left] at c
    obtain ⟨j, hj⟩ := List.getElem?_of_mem c
    have e1 := r.ops (g0.op.length + j) v (by rw [r.op, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj)
    have e2 := r.ops i v hv'
    have := (List.getElem?_eq_some_iff.mp hv).1
    omega
  · rw [h2] at hn; obtain ⟨T, hT⟩ := fv0 n hn; exact ⟨T, q.D _ _ hT⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.Nst.out
#print axioms ConPanqueque.Lift.Sh.open_wp
#print axioms ConPanqueque.Lift.Sh.close_wp
