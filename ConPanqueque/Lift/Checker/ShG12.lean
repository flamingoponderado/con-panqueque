import ConPanqueque.Lift.Checker.ShG11

/-!
# the group: the type of an application

`sc_inf1` on `F a1 ... an`.  The arguments stand in the scratch stack (behind the parts of a projection, if `F` is one).
What holds after `i` of them is `ApI`: the type of `F a1 ... ai` is the term at hand with the last few arguments put in,
and its levels instantiated.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- **The arguments of a term are put behind others.** -/
theorem args3_wp (K : Kx p φ X) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) {ps : List Expr} (hp : Args s.mem g.D t ps) {a : W} (ha : a = nw (t + 4 * ps.length)) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst s.mem g t [] s'.mem g) φ N s' g → Args s'.mem g.D t (ps ++ E.getAppArgs) → t + 4 * ps.length + 4 * E.getAppArgs.length + 64 ≤ 148176367616 → wp (k (nw E.getAppArgs.length)) Q X s') : wp (PM.call (Nm.l_sc_args p.C (nw e) a) k PM.throw) Q X s := by
  have tk := hG.ok
  obtain ⟨p1, p2, p3, p4⟩ := hp
  subst ha
  refine wp_callN hA.clk (fun _ => sc_args4_wp K.hY K.hφ ⟨hA.dec.inv, ⟨rfl, rfl⟩, hA.dec.ffi, hA.dec.clk⟩ he (by omega) (by omega) (by omega)) ?_
  rintro _ s' hc ⟨rfl, h1, h2, h3, h4, -, h5, h6⟩
  have h5 : ∀ j, j < 2 ^ 64 → ¬ (t + 4 * ps.length - (t + 4 * ps.length) % 8 ≤ j ∧ j < t + 4 * ps.length + 4 * E.getAppArgs.length) → s'.mem (nw j) = s.mem (nw j) := h5
  have h6 : ∀ k, k % 4 = 0 → k < t + 4 * ps.length → rd s'.mem k = rd s.mem k := h6
  have h := Nst.ent (m' := s'.mem) (t' := t) K.hY.fr K.hY.dm hG hA (fun j a b c => h5 j a (by omega)) (by rw [← hG.ss _ _ hA.r]; unfold ssp; rw [h5 68719477760 (by decide) (by omega)]) (Nat.le_refl _)
  refine hk s' ⟨h.inv, h.r, h4, hc⟩ ⟨p1, p2, by rw [List.length_append]; omega, fun j hj => ?_⟩ h1
  by_cases c : j < ps.length
  · rw [h6 _ (by omega) (by omega), List.getElem_append_left c]; exact p4 j c
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - ps.length) _ (List.getElem?_eq_getElem (by rw [List.length_append] at hj; omega))
    rwa [show t + 4 * ps.length + 4 * (j - ps.length) = t + 4 * j by omega] at this

/-- The last `i - j` of the first `i`. -/
theorem Args.win {m : W → W} {D : Nat → Option Expr} {b : Nat} {as : List Expr} (h : Args m D b as) {i j : Nat} (hi : i ≤ as.length) (hj : j ≤ i) : Arb m D (b + 4 * j) (i - j) (argV as i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, show b + 4 * j + 4 * (i - j - 1 - k) = b + 4 * (i - 1 - k) by omega]
  exact h4 _ _

/-- What comes out of an instance has no loose variable and no other variables. -/
theorem Ins0.sub {g : Gs} {lv d n : Nat} {I : NM.Inst} {B E : Expr} {v : Nat → Expr} {m : W → W} (h : Ins0 g lv d I) (hi : Inv p m g) (hd : g.D d = some B) (hv : Vls E n v) (h1 : NM.rng B ≤ n) (h2 : NM.rng B < 65535) (h3 : LeavesSub B E) :
    NM.rng (inl I v n B 0) = 0 ∧ LeavesSub (inl I v n B 0) E := by
  refine hv.ins (by rw [rng_lf]; exact h1) (by rw [rng_lf]; exact h2) ?_
  rcases h with ⟨-, rfl⟩ | ⟨-, c, -⟩
  · rw [lf_id]; exact h3
  · intro l q
    rw [lf_leaves (Bool.eq_false_iff.2 fun q => absurd ((hi.rows.fv _ _ hd).2 q) (by have n1 : N1 = 2281701376 := rfl; have n3 : N3 = 2290089984 := rfl; omega))] at q
    exact nomatch q

/-- After `i` arguments, the last `i - j` of them not put in yet. -/
def ApI (p : Pm) (φ : HolFfiState σ) (N : Nat) (R : (W → W) → Gs → Prop) (f : Bool) (E H : Expr) (as al : List Expr) (n0 i j ft lv : Nat) (s : St σ) : Prop :=
  ∃ g B I, At p R φ N s g ∧ j ≤ i ∧ n0 ≤ i ∧ i ≤ al.length ∧ g.D ft = some B ∧ NM.rng B ≤ i - j ∧ NM.rng B < 65535 ∧ LeavesSub B E ∧ Ins0 g lv ft I ∧ Der p.env (.ty f (Expr.mkAppN H (as.take (i - n0))) (inl I (argV al i) (i - j) B 0))

theorem step_inf1_app (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (F0 Y : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some (.app F0 Y)) (hE : Sb op (.app F0 Y)) :
    wp (Nm.l_sc_inf1 p.C (nw e) (fw f)) (Fc p R φ N g (.app F0 Y) (.ty f (.app F0 Y) ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have tk := hG.ok
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he
  obtain ⟨Rl, row⟩ := K.hT.row
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨r1, _, _, nh, -, -, r3, -, -, d3, -⟩ := hA.inv.rdApp hC he
  generalize hH : F0.getAppFn = H at d3
  have hsH : LeavesSub H (.app F0 Y) := by rw [← hH]; exact leaves_fn (e := .app F0 Y)
  have hrH : NM.rng H = 0 := by have := (rng_args hE.1).1; rwa [show (Expr.app F0 Y).getAppFn = H from hH] at this
  obtain ⟨th, sn, _, i, rH, th1, -, -, -, h1', -⟩ := hA.inv.dec hC d3
  refine wp_ev r1 (wp_retS (wp_seqS (wp_pos (show nw 4 = 4 from rfl) (wp_ev (ld_top K hG hA.r) (wp_ev r3 (wp_ev h1' (wp_popS ?_)))))))
  refine wp_sr (fun vs s' => ∃ ft ps g1, vs = [nw ft, 0, nw ps.length, nw t, nw 4, nw e, fw f] ∧ At p R φ N s' g1 ∧ Up g g1 ∧ Args s'.mem g1.D t ps ∧ (∀ a ∈ ps, NM.rng a = 0 ∧ LeavesSub a (.app F0 Y)) ∧ (ft = 0 ∧ ps = [] ∨
      ∃ B, g1.D ft = some B ∧ B.hasFvar = false ∧ NM.rng B ≤ ps.length ∧ NM.rng B < 65535 ∧ Der p.env (.ty f H (ins (argV ps ps.length) ps.length B 0)))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨0, [], g, rfl, hA, Up.refl _, ⟨tk.1, tk.2.1, by show t + 4 * 0 ≤ _; omega, fun j h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => (nomatch h), .inl ⟨rfl, rfl⟩⟩
    obtain rfl := (tgt th1 (by decide)).1 q
    cases rH with | @proj _ _ _ U q0 q1 q2 =>
    refine wp_ev r3 (wp_sr (fun vs s' => ∃ ft ps g1 B, vs = [nw ft, 0, 0, nw t, nw 4, nw e, fw f] ∧ s'.mem (nw 68720001112) = nw ps.length ∧ At p R φ N s' g1 ∧ Up g g1 ∧ Args s'.mem g1.D t ps ∧ (∀ a ∈ ps, NM.rng a = 0 ∧ LeavesSub a (.app F0 Y)) ∧
      g1.D ft = some B ∧ B.hasFvar = false ∧ NM.rng B ≤ ps.length ∧ NM.rng B < 65535 ∧ Der p.env (.ty f (.proj (g.A.name sn) i U) (ins (argV ps ps.length) ps.length B 0))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_)
    · refine (wp_callN hA.clk (fun hc => (ih _ hc).pty R op t hG _ _ nh _ i U f hA.dc d3 ((hE.sub hrH hsH).sub hrH fun l q => by rw [Expr.fvarLeaves]; exact q)) ?_)
      rintro _ s1 _ ⟨g1, n, B, as, rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, h1, u1⟩
      exact wp_pure ⟨n, as, g1, B, rfl, b7, h1.le hA.dec.clk, u1, b5, fun a h => ⟨(b6 a h).1, LeavesSub.trans' (b6 a h).2 hsH⟩, b1, b2, b3, b4, b9⟩
    rintro _ s1 ⟨n, as, g1, B, rfl, b7, h1, u1, b5, b6, b1, b2, b3, b4, b9⟩
    refine wp_ev (ld64_nw hC (k := 68720001112) (by decide) (by decide) (by decide)) (wp_pure ⟨n, as, g1, ?_, h1, u1, b5, b6, .inr ⟨B, b1, b2, b3, b4, b9⟩⟩)
    show [nw n, 0, s1.mem (nw 68720001112), _, _, _, _] = _
    rw [b7]
  rintro _ s1 ⟨ft, ps, g1, rfl, h1, u1, arp, hps, hft⟩
  refine args3_wp K hG h1 (u1.D _ _ he) arp (by show nw t + nw ps.length <<< (2 : Nat) = _; rw [nw_shl (by have := arp.2.2.1; omega)]; exact nw_add _ _) fun s2 h2 ar2 len2 => ?_
  generalize has : (Expr.app F0 Y).getAppArgs = as at *
  have hal : (ps ++ as).length = ps.length + as.length := List.length_append
  have hm : nw as.length + nw ps.length = nw (ps ++ as).length := by rw [nw_add, hal, Nat.add_comm]
  show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t + (nw as.length + nw ps.length + 2) <<< (2 : Nat) &&& 18446744073709551608)) _) _ _ _
  rw [hm, round8 (by omega) (by omega)]
  have hss := hG.ss _ _ h1.r
  generalize hT' : (t + 4 * ((ps ++ as).length + 2)) / 8 * 8 = T'
  refine top_wp K (by rw [hss]; omega) h2 (by rw [hss]; omega) (by omega) fun s3 h3 e3 => wp_popS ?_
  have h0 : 143881404416 ≤ ssp s1.mem := by rw [hss]; omega
  have hop := (hG.op _ _ h1.r).1
  have hG3 : Cg (Nst s1.mem g1 T' [] s3.mem g1) op T' := by rw [← hop, ← List.append_nil g1.op]; exact Nst.cg ⟨by omega, by omega, by omega⟩
  have ar3 : Args s3.mem g1.D t (ps ++ as) := ar2.cp fun k a b => e3 k (by omega) (by omega)
  have hargs : ∀ m g', Nst s1.mem g1 T' [] s3.mem g1 m g' → Args m g'.D t (ps ++ as) := fun m g' h => h.args ar3 (by omega) (by omega)
  have hall : ∀ a ∈ ps ++ as, NM.rng a = 0 ∧ LeavesSub a (.app F0 Y) := fun a h => (List.mem_append.1 h).elim (hps a) fun h => by
    rw [← has] at h; exact ⟨(rng_args hE.1).2 a h, leaves_args a h⟩
  have hv : ∀ i, i ≤ (ps ++ as).length → ∀ k, k ≤ i → Vls (.app F0 Y) k (argV (ps ++ as) i) := fun i hi k hk j hj => by
    unfold argV; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hall _ (List.getElem_mem _)
  clear hall ar2 arp
  have up3 : ∀ {s' : St σ} {g' : Gs}, At p (Nst s1.mem g1 T' [] s3.mem g1) φ N s' g' → Up g1 g' := fun h => h.r.up
  generalize hR3 : Nst s1.mem g1 T' [] s3.mem g1 = R3 at *
  generalize hM : (ps ++ as).length = M at *
  -- the head
  refine wp_sr (fun vs s' => ∃ lv ft, vs = [nw lv, nw M, nw ft, nw 0, nw ps.length, nw t, nw 4, nw e, fw f] ∧ ((ft = 0 ∧ lv = 0 ∧ ps = [] ∧ ∃ g', At p R3 φ N s' g') ∨ N0 < ft ∧ ApI p φ N R3 f (.app F0 Y) H as (ps ++ as) ps.length ps.length 0 ft lv s')) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · have hw : ∀ {x : W}, x = 0 → [x, nw as.length + nw ps.length, nw ft, 0, nw ps.length, nw t, nw 4, nw e, fw f] = [nw 0, nw M, nw ft, nw 0, nw ps.length, nw t, nw 4, nw e, fw f] := fun h => by rw [h, hm]; rfl
    refine wp_ite (fun q => ?_) fun q => wp_pure ?_
    rotate_left
    · rcases hft with ⟨rfl, -⟩ | ⟨B, b1, b2, b3, b4, b5⟩
      · exact absurd rfl q
      have b1' := h3.r
      have b1 := (up3 h3).D _ _ b1
      refine ⟨0, ft, hw rfl, .inr ⟨h3.inv.rows.ne0 b1, g1, B, NM.Inst.id, h3, Nat.zero_le _, Nat.le_refl _, by rw [List.length_append]; omega, b1, b3, b4, lvs0 b2, .inl ⟨rfl, rfl⟩, ?_⟩⟩
      rw [Nat.sub_self, inl_id, Nat.sub_zero]
      have : ins (argV (ps ++ as) ps.length) ps.length B 0 = ins (argV ps ps.length) ps.length B 0 :=
        ins_congr (Nat.le_refl _) (fun j hj => by unfold argV; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]) (bounded_of_rng' b4 (by omega))
      rw [this]; exact b5
    have q : ft = 0 := by
      rcases hft with ⟨c, -⟩ | ⟨B, b1, -⟩
      · exact c
      · exact (nw_iff (b := 0) (by have := h1.inv.rows.lt32 b1; omega) (by decide)).1 q
    subst q
    have hps0 : ps = [] := by
      rcases hft with ⟨-, c⟩ | ⟨B, b1, -⟩
      · exact c
      · have := h1.inv.rows.ne0 b1; omega
    clear hft
    subst hps0
    obtain ⟨-, _, _, nh', -, -, k3, -, -, k4, -⟩ := h3.inv.rdApp hC (u1.D _ _ he)
    rw [hH] at k4
    obtain ⟨th, kc, kl, _, rH, th1, -, -, -, k5, k6, k7, -⟩ := h3.inv.dec hC k4
    have stay : ∀ {s' : St σ} {g' : Gs} {x : W}, x = 0 → At p R3 φ N s' g' → ∃ lv ft, [x, nw as.length + nw ([] : List Expr).length, 0, 0, nw ([] : List Expr).length, nw t, nw 4, nw e, fw f] = [nw lv, nw M, nw ft, nw 0, nw ([] : List Expr).length, nw t, nw 4, nw e, fw f] ∧
        ((ft = 0 ∧ lv = 0 ∧ ([] : List Expr) = [] ∧ ∃ g', At p R3 φ N s' g') ∨ N0 < ft ∧ ApI p φ N R3 f (.app F0 Y) H as ([] ++ as) ([] : List Expr).length ([] : List Expr).length 0 ft lv s') := fun h h' => ⟨0, 0, by rw [h, hm]; rfl, .inl ⟨rfl, rfl, rfl, _, h'⟩⟩
    refine wp_ev k3 (wp_ev k5 (wp_ite (fun q => ?_) fun _ => wp_pure (stay rfl h3)))
    obtain rfl := (tgt th1 (by decide)).1 q
    cases rH with | const c27 cls =>
    obtain ⟨z, z1, -⟩ := sct hC h3 k4
    refine wp_ev z1 (wp_ev z1 (wp_ite (fun _ => ?_) fun _ => wp_pure (stay rfl h3)))
    have z2 := (h3.inv.cw hC k4 (m' := s3.mem)).1.2
    refine wp_ev z2 (wp_ite (fun _ => wp_ev z2 ?_) fun _ => wp_pure (stay rfl h3))
    obtain ⟨m4, w1, h4⟩ := h3.cst K.hY hG3.cl.cla.clo k4 (nw (rd s3.mem (col nh' + 4)) + 4)
    refine wp_upd w1 ?_
    have hc3 := hG3.cl.cla.clo
    generalize hs4 : ({ s3 with mem := m4 } : St σ) = s4 at h4
    clear hs4 h3 z1 z2 w1 k5 k6 k7
    generalize g1.A.name kc = cN at *
    generalize g1.A.lvls kl = cU at *
    obtain ⟨-, a, b, k6, k7, ha, hb, -, rfl, rfl⟩ := h4.inv.rdConst hC k4
    obtain ⟨w, hw⟩ := row _ _ h4.inv a ha
    refine wp_ev k6 (wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => wp_throw (bad h4)) fun q => ?_)))
    obtain ⟨ci, hci⟩ := kind_none fun c => q (by rw [c]; rfl)
    obtain ⟨x, ty, _, _, x1, x2, x3, x4, ⟨x5, x6, -⟩, -⟩ := hw.gen _ hci
    obtain ⟨l1, l2⟩ := K.hT.ll _ _ h4.inv b hb
    have l28 : ci.toConstantVal.levelParams.length < 2 ^ 32 := by
      obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ h4.inv _ _ x2
      omega
    refine wp_ev k7 (wp_ev l1 (wp_ev hw.ix (wp_ev x3 (wp_ite (fun _ => wp_throw (bad h4)) fun q => ?_))))
    have hl : (g1.A.lvls b).length = ci.toConstantVal.levelParams.length := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
    obtain ⟨fl, -, f2, -⟩ := h4.inv.rdFl hC x6
    refine wp_ev hw.ix (wp_ev x4 (wp_ev f2 (wp_ite (fun _ => wp_pure (stay rfl h4)) fun _ => wp_ev hw.ix (wp_ev x1 (wp_ev k7 (wp_popS ?_))))))
    refine wp_sr (fun vs s' => ∃ i g5, vs = [nw a, nw nh', nw i, nw as.length + nw ([] : List Expr).length, 0, 0, nw ([] : List Expr).length, nw t, nw 4, nw e, fw f] ∧ At p R3 φ N s' g5 ∧ Up g1 g5 ∧ i < g5.A.nin ∧ g5.A.inst i = NM.Inst.mk' ci.toConstantVal.levelParams (g1.A.lvls b)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · refine wp_nx hc3 h4 (K.hS.im X _ g1 x b _ K.hY h4.dec.inv (K.hφ.same h4.dec.ffi) x2 hb) ?_
      rintro _ s5 g5 h5 u5 ⟨i, rfl, i1, i2⟩
      exact wp_pure ⟨i, g5, rfl, h5, u5, i1, i2⟩
    clear h4
    rintro _ s5 ⟨i, g5, rfl, h5, u5, i1, i2⟩
    have i27 := (K.hS.ok _ _ h5.inv).2.2.2
    refine wp_ite (fun q => wp_pure (stay q h5)) fun qi => ?_
    obtain ⟨w, hw⟩ := row _ _ h5.inv a ha
    obtain ⟨_, ty, _, _, -, -, -, x4, ⟨y1, y2, y3, y4⟩, -⟩ := hw.gen ci (by rw [u5.A.name]; exact hci)
    obtain ⟨v, v1, v2⟩ := h5.inv.rdG hC y2
    refine wp_ev hw.ix (wp_ev x4 (wp_ev v1 (wp_ite (fun _ => wp_throw (bad h5)) fun q => wp_pure ?_)))
    have hr : NM.rng ci.toConstantVal.type = 0 := by
      rw [v2] at q
      exact (nw_iff (b := 0) (by have := NM.rng_le ci.toConstantVal.type; omega) (by decide)).1 (Classical.not_not.1 q)
    refine ⟨i, ty, by rw [← hm]; rfl, .inr ⟨h5.inv.rows.ne0 y2, g5, _, _, h5, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, y2, by rw [hr]; exact Nat.zero_le _, by rw [hr]; decide, lvs0 y3, .inr ⟨fun c => qi (by rw [c]; rfl), y1, i1, rfl⟩, ?_⟩⟩
    rw [inl_out (bounded_of_rng (by decide) (Nat.le_of_eq hr)), i2, show lf (NM.Inst.mk' ci.toConstantVal.levelParams (g1.A.lvls b)) ci.toConstantVal.type = _ from NM.Inst.mk'_inst _ hl]
    exact .tyConst hci hl
  clear h3
  have sE' : ∀ {n : Nat} {x : Expr}, NM.rng x ≤ n → NM.rng x < 65535 → LeavesSub x (.app F0 Y) → Bd op n x := fun h1 h2 h3 => ⟨h1, h2, fun l q => hE.2 l (h3 l q)⟩
  have hal2 : (ps ++ as).length = ps.length + as.length := List.length_append
  have hcl3 := hG3.cl.cla
  -- its type
  rintro _ s4 ⟨lv, ft, rfl, h4⟩
  refine wp_sr (fun vs s' => ∃ lv ft, vs = [nw lv, nw M, nw ft, nw 0, nw ps.length, nw t, nw 4, nw e, fw f] ∧ ApI p φ N R3 f (.app F0 Y) H as (ps ++ as) ps.length ps.length 0 ft lv s') (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · rcases h4 with ⟨rfl, rfl, rfl, g4, h4⟩ | ⟨n0, h4⟩
    · refine wp_pos (show nw 0 = 0 from rfl) ?_
      obtain ⟨-, _, _, nh', -, -, k3, -, -, k4, -⟩ := h4.inv.rdApp hC ((up3 h4).D _ _ (u1.D _ _ he))
      rw [hH] at k4
      refine wp_ev k3 (cFc h4 (fun hc => (ih _ hc).inf R3 op T' hG3 _ _ nh' H f h4.dc k4 (hE.sub hrH hsH)) fun s5 g5 r T h5 u5 c1 c2 c3 c4 => wp_pure ⟨0, r, rfl, g5, T, NM.Inst.id, h5, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, c1, by rw [c4]; exact Nat.zero_le _, by rw [c4]; decide, LeavesSub.trans' c3 hsH, .inl ⟨rfl, rfl⟩, ?_⟩)
      show Der p.env (.ty f H (inl NM.Inst.id _ 0 T 0))
      rw [inl_id, ins_zero]; exact c2
    · refine wp_neg (fun q => ?_) (wp_pure ⟨lv, ft, rfl, h4⟩)
      obtain ⟨g4, B, I, h4, -, -, -, b1, -⟩ := h4
      have q : ft = 0 := (nw_iff (b := 0) (by have := h4.inv.rows.lt32 b1; omega) (by decide)).1 q
      omega
  clear h4
  rintro _ s4 ⟨lv, ft, rfl, h4⟩
  refine wp_sr (fun vs s' => ∃ j ft lv, vs = [nw lv, nw M, nw ft, nw j, nw M, nw t, nw 4, nw e, fw f] ∧ ApI p φ N R3 f (.app F0 Y) H as (ps ++ as) ps.length M j ft lv s') (fun _ _ => False) (by exact fun _ _ h => h.elim)
    (wp_while (fun vs s' => ∃ i j ft lv, vs = [nw lv, nw M, nw ft, nw j, nw i, nw t, nw 4, nw e, fw f] ∧ ApI p φ N R3 f (.app F0 Y) H as (ps ++ as) ps.length i j ft lv s') ?_ ⟨ps.length, 0, ft, lv, rfl, h4⟩) ?_
  · clear h4
    rintro _ s4 ⟨i, j, ft, lv, rfl, g4, B, I, h4, ji, n0, iM, b1, b2, b3, b4, b5, b6⟩
    rw [hM] at iM
    refine ⟨if nw i < nw M then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw i < nw M := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : i = M := by omega
      exact ⟨j, ft, lv, rfl, g4, B, I, h4, ji, n0, by omega, b1, b2, b3, b4, b5, b6⟩
    have hi : i < M := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have h4 := h4.dec
    revert h4; generalize s4.dec = s4; intro h4
    have wa : ∀ {j : Nat}, j ≤ M → (nw t + nw j <<< (2 : Nat) : W) = nw (t + 4 * j) := fun h => by rw [nw_shl (by omega)]; exact nw_add _ _
    -- the type is a function type
    obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := h4.inv.dec hC b1
    refine wp_ev r1 (wp_sr (fun vs' s' => ∃ j ft lv g5 D C I, vs' = [nw lv, nw M, nw ft, nw j, nw i, nw t, nw 4, nw e, fw f] ∧ At p R3 φ N s' g5 ∧ j ≤ i ∧ g5.D ft = some (.forallE D C) ∧ NM.rng (.forallE D C) ≤ i - j ∧ NM.rng (.forallE D C) < 65535 ∧ LeavesSub (.forallE D C) (.app F0 Y) ∧
      Ins0 g5 lv ft I ∧ Der p.env (.ty f (Expr.mkAppN H (as.take (i - ps.length))) (inl I (argV (ps ++ as) i) (i - j) (.forallE D C) 0))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_)
    · refine wp_ite (fun _ => ?_) fun q => wp_pure ?_
      rotate_left
      · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
        cases rr with | pi d1 d2 d3 d4 => exact ⟨j, ft, lv, g4, _, _, I, rfl, h4, ji, b1, b2, b3, b4, b5, b6⟩
      have vL := b5.sub h4.inv b1 (hv i (by omega) (i - j) (by omega)) b2 b3 b4
      refine wp_sr (fun vs' s' => ∃ r g5, vs' = [nw lv, nw M, nw r, nw j, nw i, nw t, nw 4, nw e, fw f] ∧ At p R3 φ N s' g5 ∧ g5.D r = some (inl I (argV (ps ++ as) i) (i - j) B 0)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
      · show wp ((Nm.l_sc_instl p.C (nw ft) (nw t + nw j <<< (2 : Nat)) (nw i - nw j) (nw lv)).call _ _) _ _ _
        rw [wa (by omega), nw_sub ji (by omega)]
        exact cA h4 (instl0_wp K hG3.cl hG3.tp h4.dec b1 ((hargs _ _ h4.dec.r).win (by omega) ji) b3 b2 b5 fun _ => by rw [hG3.ss _ _ h4.dec.r]; omega) fun s5 g5 r h5 u5 e5 => wp_pure ⟨r, g5, rfl, h5, e5⟩
      rintro _ s5 ⟨r, g5, rfl, h5, e5⟩
      refine wp_sr (fun vs' s' => ∃ r g6 W', vs' = [nw 0, nw M, nw r, nw i, nw i, nw t, nw 4, nw e, fw f] ∧ At p R3 φ N s' g6 ∧ g6.D r = some W' ∧ NM.rng W' = 0 ∧ LeavesSub W' (.app F0 Y) ∧ Der p.env (.ty f (Expr.mkAppN H (as.take (i - ps.length))) W')) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
      · exact cFc h5 (fun hc => (ih _ hc).whnf R3 op T' hG3 _ _ r _ h5.dc e5 (hE.sub vL.1 vL.2)) fun s6 g6 r6 W' h6 u6 c1 c2 c3 c4 => wp_pure ⟨r6, g6, W', rfl, h6, c1, c4, LeavesSub.trans' c3 vL.2, .tyRed b6 c2⟩
      rintro _ s6 ⟨r6, g6, W', rfl, h6, c1, c2, c3, c4⟩
      obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := h6.inv.dec hC c1
      refine wp_ev r1 (wp_ite (fun _ => wp_throw (bad h6)) fun q => wp_pure ?_)
      obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
      cases rr with | pi d1 d2 d3 d4 =>
      refine ⟨i, r6, 0, g6, _, _, NM.Inst.id, rfl, h6, Nat.le_refl _, c1, by rw [c2]; exact Nat.zero_le _, by rw [c2]; decide, c3, .inl ⟨rfl, rfl⟩, ?_⟩
      rw [Nat.sub_self, inl_id, ins_zero]; exact c4
    clear h4 b6 b5 b4 b3 b2 b1 r1 rr
    rintro _ s5 ⟨j, ft, lv, g5, D, C, I, rfl, h5, ji, b1, b2, b3, b4, b5, b6⟩
    have hget : (ps ++ as)[i]? = some ((ps ++ as)[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    generalize (ps ++ as)[i]'(by omega) = a at hget
    have hget' : as[i - ps.length]? = some a := by rw [← hget, List.getElem?_append_right n0]
    have ha := hv (i + 1) (by omega) 1 (by omega) 0 (by omega)
    rw [show argV (ps ++ as) (i + 1) 0 = a by rw [argV_succ _ hget]; rfl] at ha
    have f5 := h5.inv.rows.lt32 b1
    obtain ⟨⟨rD1, rD2⟩, rC1, rC2⟩ : (NM.rng D ≤ i - j ∧ NM.rng D < 65535) ∧ NM.rng C ≤ i - j + 1 ∧ NM.rng C < 65535 := by
      have := NM.rng_le C
      have e : NM.rng (.forallE D C) = max (NM.rng D) (NM.rng C - 1 + NM.rng C / 65535) := rfl
      rw [e] at b2 b3; omega
    have lD : LeavesSub D (.app F0 Y) := fun l q => b4 l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ q)
    have lC : LeavesSub C (.app F0 Y) := fun l q => b4 l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ q)
    have hvk := hv i (by omega) (i - j) (by omega)
    have child : ∀ {g' : Gs} {x : Nat}, Ins0 g' lv ft I → x < ft → Ins0 g' lv x I := fun h hx => h.imp id fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩
    refine wp_sr (fun vs' s' => vs' = [nw lv, nw M, nw ft, nw j, nw i, nw t, nw 4, nw e, fw f] ∧ ∃ g6, At p R3 φ N s' g6 ∧ Up g5 g6 ∧ (f = true → Der p.env (.chk a (inl I (argV (ps ++ as) i) (i - j) D 0)))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · cases f with
      | false => exact wp_pos rfl (wp_pure ⟨rfl, g5, h5, Up.refl _, fun h => nomatch h⟩)
      | true =>
        refine wp_neg (show ¬ (fw true = 0) by decide) ?_
        obtain ⟨ra, ra1, ra2⟩ := (hargs _ _ h5.r).ld hC hget
        obtain ⟨_, da, _, _, rr, -, -, -, -, -, k2, -⟩ := h5.inv.dec hC b1
        cases rr with | pi d1 d2 d3 d4 =>
        refine wp_ev ra1 (wp_ev k2 ?_)
        show wp ((Nm.l_sc_ca p.C (nw ra) (nw da) (nw t + nw j <<< (2 : Nat)) (nw i - nw j) (nw lv)).call _ _) _ _ _
        rw [wa (by omega), nw_sub ji (by omega)]
        refine wp_callN h5.clk (fun hc => (ih _ hc).ca R3 op T' hG3 _ _ ra da _ _ lv a D (argV (ps ++ as) i) I h5.dc ra2 (hE.sub ha.1 ha.2) d1 (fun m g' h => (hargs m g' h).win (by omega) ji) (hvk.sb hE) rD1 rD2 (fun l q => hE.2 l (lD l q)) (child b5 d3) fun _ => by omega) ?_
        rintro _ s6 _ ⟨g6, h6, u6, ok⟩
        exact wp_pure ⟨rfl, g6, h6.le h5.dec.clk, u6, fun _ => ok⟩
    rintro _ s6 ⟨rfl, g6, h6, u6, ok⟩
    obtain ⟨_, _, cb, _, rr, -, -, -, -, -, -, k3, -⟩ := h6.inv.dec hC (u6.D _ _ b1)
    cases rr with | pi d1 d2 d3 d4 =>
    refine wp_ev k3 (wp_pure ⟨i + 1, j, cb, lv, ?_, g6, C, I, h6, by omega, by omega, by omega, d2, by omega, rC2, lC, child (b5.up u6) d4, ?_⟩)
    · show [nw lv, nw M, nw cb, nw j, nw i + 1, _, _, _, _] = _
      rw [show (nw i + 1 : W) = nw (i + 1) from nw_add i 1]
    · rw [show i + 1 - ps.length = i - ps.length + 1 by omega, mkAppN_take_succ H as hget', argV_succ _ hget, show i + 1 - j = i - j + 1 by omega]
      have := Der.tyApp (f := f) b6 ok
      unfold inl
      rw [← ins_cons (Sb.cl (hvk.sb hE))]
      exact this
  clear h4
  rintro _ s5 ⟨j, ft, lv, rfl, g5, B, I, h5, ji, n0, iM, b1, b2, b3, b4, b5, b6⟩
  rw [show M - ps.length = as.length by omega, List.take_length] at b6
  have vL := b5.sub h5.inv b1 (hv M (by omega) (M - j) (by omega)) b2 b3 b4
  refine wp_sr (fun vs' s' => ∃ r g6, vs' = [nw lv, nw M, nw r, nw j, nw M, nw t, nw 4, nw e, fw f] ∧ At p R3 φ N s' g6 ∧ g6.D r = some (inl I (argV (ps ++ as) M) (M - j) B 0)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · show wp ((Nm.l_sc_instl p.C (nw ft) (nw t + nw j <<< (2 : Nat)) (nw M - nw j) (nw lv)).call _ _) _ _ _
    rw [nw_shl (by omega), nw_add, nw_sub ji (by omega)]
    exact cA h5 (instl0_wp K hG3.cl hG3.tp h5.dec b1 ((hargs _ _ h5.dec.r).win (by omega) ji) b3 b2 b5 fun _ => by rw [hG3.ss _ _ h5.dec.r]; omega) fun s6 g6 r h6 u6 e6 => wp_pure ⟨r, g6, rfl, h6, e6⟩
  rintro _ s6 ⟨r, g6, rfl, h6, e6⟩
  subst hR3
  refine out_wp K hG h1 h6 fun s7 h7 u7 => wp_pure ⟨g6, r, rfl, ⟨_, e6, ?_, vL.2, vL.1⟩, h7, u1.trans u7⟩
  have hb : Expr.mkAppN H as = .app F0 Y := by rw [← hH, ← has]; exact Expr.mkAppN_getApp (.app F0 Y)
  rwa [hb] at b6

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_inf1_app
