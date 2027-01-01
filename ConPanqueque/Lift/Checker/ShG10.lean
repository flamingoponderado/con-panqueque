import ConPanqueque.Lift.Checker.ShG9

/-!
# the group: a term against a type

`sc_chk`: a λ is walked together with the function type.  What holds after `i` binders is `ChI`: if the body at hand has
the type at hand (the values put in), then the term has its type.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- What stands behind `k` binders (λ 5, Π 6). -/
def unb (t : Nat) : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, e => match unb t k e with
    | some (.lam _ b) => if t = 5 then some b else none
    | some (.forallE _ b) => if t = 5 then none else some b
    | _ => none

theorem unb_succ {t k : Nat} {e T C : Expr} (h : unb t k e = some (bn t T C)) : unb t (k + 1) e = some C := by
  unfold unb; rw [h]; unfold bn
  by_cases c : t = 5
  · rw [ite_eq_left c]; exact ite_eq_left c
  · rw [ite_eq_right c]; exact ite_eq_right c

theorem unb_lt {t : Nat} {E : Expr} {i : Nat} : ∀ {n : Nat} {Z : Expr}, unb t n E = some Z → i < n → ∃ T C, unb t i E = some (bn t T C)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, Z, h, hi => by
    have : ∃ T C, unb t n E = some (bn t T C) := by
      unfold unb at h
      split at h
      · rename_i T C q; split at h
        · rename_i c; exact ⟨T, C, by rw [q]; unfold bn; rw [ite_eq_left c]⟩
        · exact nomatch h
      · rename_i T C q; split at h
        · exact nomatch h
        · rename_i c; exact ⟨T, C, by rw [q]; unfold bn; rw [ite_eq_right c]⟩
      · exact nomatch h
    by_cases c : i = n
    · rw [c]; exact this
    · obtain ⟨T, C, q⟩ := this; exact unb_lt q (by omega)

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- **The type at a term**, or 0. -/
theorem sct (hC : Dm p.C) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    ∃ z : W, ld32 p.C s.mem (214748366848 + nw e <<< (4 : Nat)) = some z ∧ (z * z >>> (31 : Nat) = 0 ∨ ∃ w, z * z >>> (31 : Nat) = nw w ∧ N0 ≤ w ∧ w < 2 ^ 32 ∧ Fct p.env g.D E (.ty true E ·) w) := by
  have n0 : N0 = 2147483648 := rfl
  have v32 := rd_lt s.mem (col e)
  have ce := hA.inv.cells.at_ _ _ he
  refine ⟨_, (hA.inv.cw hC he).1.1, ?_⟩
  by_cases q : N0 ≤ rd s.mem (col e)
  · have : nw (rd s.mem (col e)) >>> (31 : Nat) = 1 := by
      refine (nw_eq (n := 1) ?_)
      rw [BitVec.toNat_ushiftRight, nw64 (by omega), Nat.shiftRight_eq_div_pow]; omega
    exact .inr ⟨_, by rw [this]; exact BitVec.mul_one _, q, v32, ce.ty1 q⟩
  · have : nw (rd s.mem (col e)) >>> (31 : Nat) = 0 := by
      refine (nw_eq (n := 0) ?_)
      rw [BitVec.toNat_ushiftRight, nw64 (by omega), Nat.shiftRight_eq_div_pow]; omega
    exact .inl (by rw [this]; exact BitVec.mul_zero)

/-- After `i` binders. -/
def ChI (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (op : List Nat) (T b : Nat) (E A : Expr) (n i w x : Nat) (s : St σ) : Prop :=
  ∃ g vs mc gc v Xe We, vs.length = i ∧ i ≤ n ∧ At p (Nst m0 g0 T vs mc gc) φ N s g ∧ Arb mc gc.D b i v ∧ (∀ j, j < i → Sb (op ++ vs) (v j)) ∧ g.D x = some Xe ∧ unb 5 i E = some Xe ∧ Bd op i Xe ∧
    g.D w = some We ∧ Bd (op ++ vs) i We ∧ (Der p.env (.chk (ins v i Xe 0) (ins v i We 0)) → Der p.env (.chk E A))

theorem step_chk (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e a : Nat) (E A : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (ha : g.D a = some A) (sE : Sb op E) (sA : Sb op A) :
    wp (Nm.l_sc_chk p.C (nw e) (nw a)) (Bo p R φ N g (Der p.env (.chk E A))) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hc := hG.cl.cla.clo
  have n0 : N0 = 2147483648 := rfl
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he; have a32 := hA.inv.rows.lt32 ha
  have e0 := (hA.inv.lt_sn he).1
  have an := hA.inv.rows.Rng ha; unfold Rng at an
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_retS (wp_sr (fun vs s' => vs = [nw e, nw a] ∧ At p R φ N s' g ∧ ∃ T b, E = .lam T b) _ (by exact fun _ _ h => h) ?_ ?_))
  · refine wp_ite (fun _ => wp_ev r1 ?_) fun q => wp_pure ⟨rfl, hA, ?_⟩
    rotate_left
    · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
      cases rr; exact ⟨_, _, rfl⟩
    refine wp_sr (fun vs s' => vs = [nw e, nw a] ∧ At p R φ N s' g) _ (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, hA⟩
      obtain ⟨z, z1, -⟩ := sct hC hA he
      refine wp_ev z1 (wp_ev z1 (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, hA⟩))
      refine wp_callN hA.clk (fun hc => (ih _ hc).lets R op t hG _ _ e E true hA.dc he sE) ?_
      rintro _ s1 _ ⟨g1, y, Y, rfl, y1, y2, y3, -, y4, h1, u1⟩
      have h1 := h1.le hA.dec.clk
      exact wp_popS (cBo h1 (fun hc => (ih _ hc).chk R op t hG _ _ y a Y A h1.dc y1 (u1.D _ _ ha) (sE.sub y2 y3) sA) fun w s2 g2 h2 u2 ok => wp_pure ⟨g2, h2, u1.trans u2, fun q => y4 rfl _ (ok q)⟩)
    rintro _ s1 ⟨rfl, h1⟩
    refine cFc h1 (fun hc => (ih _ hc).inf R op t hG _ _ e E true h1.dc he sE) fun s2 g2 ty T h2 u2 c1 c2 c3 c4 => wp_ite (fun q => wp_pure ⟨g2, h2, u2, fun _ => ?_⟩) fun _ => wp_popS ?_
    · obtain rfl : ty = a := (nw_iff (by have := h2.inv.rows.lt32 c1; omega) (by omega)).1 q
      rw [← Option.some.inj (c1.symm.trans (u2.D _ _ ha))]; exact .chkOf c2 .cvRefl
    exact cBo h2 (fun hc => (ih _ hc).eq R op t hG _ _ ty a T A h2.dc c1 (u2.D _ _ ha) (sE.sub c4 c3) sA) fun w s3 g3 h3 u3 ok => wp_pure ⟨g3, h3, u2.trans u3, fun q => .chkOf c2 (ok q)⟩
  rintro _ s1 ⟨rfl, h1, hlam⟩
  obtain ⟨z, z1, z2⟩ := sct hC h1 he
  refine wp_ev z1 (wp_ev z1 (wp_sr (fun vs s' => vs = [nw e, nw a] ∧ At p R φ N s' g) _ (by exact fun _ _ h => h) ?_ ?_))
  · refine wp_ite (fun _ => wp_pure ⟨rfl, h1⟩) fun q => wp_popS ?_
    obtain ⟨w, w1, -, -, T, c1, c2, c3, c4⟩ := z2.resolve_left q
    rw [w1]
    exact cBo h1 (fun hc => (ih _ hc).eq R op t hG _ _ w a T A h1.dc c1 ha (sE.sub c4 c3) sA) fun w s3 g3 h3 u3 ok => wp_pure ⟨g3, h3, u3, fun q => .chkOf c2 (ok q)⟩
  clear h1 z2
  rintro _ s1 ⟨rfl, h1⟩
  have key : (nw e <<< (32 : Nat) ||| nw a : W) = nw (a + 2 ^ 32 * e) := by rw [BitVec.or_comm]; exact pair_or a32 e32
  refine wp_sr (fun vs s' => vs = [nw e, nw a] ∧ At p R φ N s' g) _ (by exact fun _ _ h => h) ?_ ?_
  · show wp ((Nm.l_tab_get p.C 68720001536 (nw e <<< (32 : Nat) ||| nw a)).call _ _) _ _ _
    rw [key]
    exact sckT_get_wp K.hY h1 ⟨e32, by omega⟩ ⟨an.1, a32⟩ he ha fun w s2 h2 ok => wp_ite (fun _ => wp_pure ⟨rfl, h2⟩) fun q => wp_pure ⟨g, h2, Up.refl _, fun _ => ok q⟩
  clear h1
  rintro _ s1 ⟨rfl, h1⟩
  refine wp_ev (ld_top K hG h1.r) (wp_popS (wp_sr (fun vs s' => ∃ k x Xe, vs = [nw x, nw k, nw t, nw e, nw a] ∧ At p R φ N s' g ∧ g.D x = some Xe ∧ unb 5 k E = some Xe ∧ x + k ≤ e) _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ k x Xe, vs = [nw x, nw k, nw t, nw e, nw a] ∧ At p R φ N s' g ∧ g.D x = some Xe ∧ unb 5 k E = some Xe ∧ x + k ≤ e) ?_ ⟨0, e, E, rfl, h1, he, rfl, Nat.le_refl _⟩) ?_))
  · rintro _ s2 ⟨k, x, Xe, rfl, h2, x1, x2, x3⟩
    obtain ⟨tg, _, c, _, rr, t1, -, -, -, r1, -, r3, -⟩ := h2.inv.dec hC x1
    refine ⟨if nw tg = 5 then 1 else 0, by show (ld8 _ _ _).bind _ = _; rw [show [nw x, nw k, nw t, nw e, nw a].getD 0 0 = nw x from rfl, r1]; rfl, fun _ => ⟨k, x, Xe, rfl, h2, x1, x2, x3⟩, fun q => ?_⟩
    have q : nw tg = 5 := Classical.byContradiction fun c => q (ite_eq_right c)
    obtain rfl := (tgt t1 (by decide)).1 q
    cases rr with | @lam _ _ _ D B d1 d2 d3 d4 =>
    refine wp_ev r3 (wp_pure ⟨k + 1, c, B, ?_, h2.dec, d2, unb_succ (T := D) (by rw [x2]; rfl), by omega⟩)
    show [nw c, nw k + 1, _, _, _] = _
    rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
  clear h1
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
  have hG' : ∀ {vs mc gc}, Cg (Nst s1.mem g T' vs mc gc) (op ++ vs) T' := fun {vs mc gc} => by rw [← hop]; exact Nst.cg ⟨by omega, by omega, by omega⟩
  refine wp_sr (fun vs s' => ∃ w x, vs = [nw n, nw w, nw x, nw n, nw t, nw e, nw a] ∧ ChI p φ N s1.mem g op T' t E A n n w x s') _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ i w x, vs = [nw i, nw w, nw x, nw n, nw t, nw e, nw a] ∧ ChI p φ N s1.mem g op T' t E A n i w x s') ?_ ⟨0, a, e, rfl, g, [], s2.mem, g, fun _ => default, E, A, rfl, Nat.zero_le _, h2, ⟨by omega, by omega, by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun j hj => absurd hj (Nat.not_lt_zero _), he, rfl, sE.bd 0, ha,
      by rw [List.append_nil]; exact sA.bd 0, by rw [ins_zero, ins_zero]; exact fun h => h⟩) ?_
  · rintro _ s3 ⟨i, w, x, rfl, g3, vs, mc, gc, v, Xe, We, vk, i1, h3, ar, sv, x4, x5, x6, w1, w2, x9⟩
    refine ⟨if nw i < nw n then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw i < nw n := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : i = n := by omega
      exact ⟨w, x, rfl, g3, vs, mc, gc, v, Xe, We, vk, i1, h3, ar, sv, x4, x5, x6, w1, w2, x9⟩
    have hi : i < n := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have h3 := h3.dec
    revert h3; generalize s3.dec = s3; intro h3
    obtain ⟨De, Be, x5'⟩ := unb_lt x2 hi
    obtain rfl : Xe = .lam De Be := Option.some.inj (x5.symm.trans x5')
    obtain ⟨bDe, bBe⟩ := bn_bd' (k := 5) (T := De) (C := Be) x6
    have up0 : ∀ {n e}, Bd op n e → Bd (op ++ vs) n e := fun h => h.mono fun _ h => List.mem_append_left _ h
    -- the type is a function type
    obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := h3.inv.dec hC w1
    refine wp_ev r1 (wp_sr (fun vs' s' => ∃ w g4 D B, vs' = [nw i, nw w, nw x, nw n, nw t, nw e, nw a] ∧ At p (Nst s1.mem g T' vs mc gc) φ N s' g4 ∧ Up g3 g4 ∧ g4.D w = some (bn 6 D B) ∧ Bd (op ++ vs) i (bn 6 D B) ∧
      (Der p.env (.chk (ins v i (.lam De Be) 0) (ins v i (.forallE D B) 0)) → Der p.env (.chk E A))) _ (by exact fun _ _ h => h) ?_ ?_)
    · refine wp_ite (fun _ => ?_) fun q => wp_pure ?_
      rotate_left
      · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
        cases rr with | pi d1 d2 d3 d4 => exact ⟨w, g3, _, _, rfl, h3, Up.refl _, w1, w2, x9⟩
      refine wp_sr (fun vs' s' => ∃ r g4, vs' = [nw i, nw r, nw x, nw n, nw t, nw e, nw a] ∧ At p (Nst s1.mem g T' vs mc gc) φ N s' g4 ∧ Up g3 g4 ∧ g4.D r = some (ins v i We 0)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
      · exact cA h3 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h3.dec w1 (h3.dec.r.arb ar (by omega) (by omega)) w2.2.1 w2.1) fun s4 g4 r h4 u4 e4 => wp_pure ⟨r, g4, rfl, h4, u4, e4⟩
      rintro _ s4 ⟨r, g4, rfl, h4, u4, e4⟩
      have sW := w2.ins sv
      refine wp_sr (fun vs' s' => ∃ r g5 W', vs' = [nw i, nw r, nw x, nw n, nw t, nw e, nw a] ∧ At p (Nst s1.mem g T' vs mc gc) φ N s' g5 ∧ Up g3 g5 ∧ g5.D r = some W' ∧ Sb (op ++ vs) W' ∧ Der p.env (.rd (ins v i We 0) W')) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
      · exact cFc h4 (fun hc => (ih _ hc).whnf _ _ _ hG' _ _ r _ h4.dc e4 sW) fun s5 g5 r5 W' h5 u5 c1 c2 c3 c4 => wp_pure ⟨r5, g5, W', rfl, h5, u4.trans u5, c1, sW.sub c4 c3, c2⟩
      rintro _ s5 ⟨r5, g5, W', rfl, h5, u5, c1, sW', c2⟩
      obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := h5.inv.dec hC c1
      refine wp_ev r1 (wp_ite (fun _ => ?_) fun q => wp_pure ?_)
      · refine wp_seqS (close_wp K.hY K.hS K.hφ h5 vk.symm fun _ s6 g6 h6 u6 => wp_pure ?_)
        exact out_wp K hG h1 h6 fun s7 h7 u7 => wp_pure (Bo.no h7 u7)
      · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
        cases rr with | @pi _ _ _ D B d1 d2 d3 d4 =>
        refine ⟨r5, g5, D, B, rfl, h5, u5, c1, sW'.bd i, fun h => x9 (.chkRed c2 ?_)⟩
        have : ins v i (.forallE D B) 0 = .forallE D B := ins_self (bounded_of_rng (by decide) (Nat.le_of_eq sW'.1))
        rwa [this] at h
    clear x9 w1 w2 h3 r1 rr
    rintro _ s4 ⟨w, g4, Dt, Bt, rfl, h4, u4, w1, w2, x9⟩
    obtain ⟨bDt, bBt⟩ := bn_bd' w2
    have x4' := u4.D _ _ x4
    obtain ⟨de, be, y1, -, y3, -⟩ := h4.inv.rdBn' hC (k := 5) (T := De) (C := Be) x4'
    obtain ⟨dt, bt, z1, -, z3, -⟩ := h4.inv.rdBn' hC w1
    have de32 := h4.inv.rows.lt32 y3; have dt32 := h4.inv.rows.lt32 z3
    refine wp_ev y1 (wp_ev z1 (wp_popS (cA h4 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h4.dec z3 (h4.dec.r.arb ar (by omega) (by omega)) bDt.2.1 bDt.1) fun s5 g5 d h5 u5 e5 => wp_popS ?_)))
    have sD : Sb (op ++ vs) (ins v i Dt 0) := bDt.ins sv
    have sD1 : Sb (op ++ vs) (ins v i De 0) := (up0 bDe).ins sv
    refine wp_sr (fun vs' s' => vs' = [nw d, nw dt, nw de, nw i, nw w, nw x, nw n, nw t, nw e, nw a] ∧ ∃ g6, At p (Nst s1.mem g T' vs mc gc) φ N s' g6 ∧ Up g5 g6 ∧
      (ins v i De 0 ≠ ins v i Dt 0 → (∃ u, Der p.env (.ty true (ins v i De 0) (.sort u))) ∧ Der p.env (.cv (ins v i De 0) (ins v i Dt 0)))) _ (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, g5, h5, Up.refl _, fun c => absurd ?_ c⟩
      rotate_left
      · obtain rfl : de = dt := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
        rw [Option.some.inj (y3.symm.trans z3)]
      refine cA h5 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h5.dec (u5.D _ _ y3) (h5.dec.r.arb ar (by omega) (by omega)) bDe.2.1 bDe.1) fun s6 g6 d1 h6 u6 e6 => wp_ite (fun _ => wp_popS ?_) fun q => wp_pure ⟨rfl, g6, h6, u6, fun c => absurd ?_ c⟩
      rotate_left
      · have e5' := u6.D _ _ e5
        obtain rfl : d1 = d := (nw_iff (by have := h6.inv.rows.lt32 e6; omega) (by have := h6.inv.rows.lt32 e5'; omega)).1 (Classical.not_not.1 q)
        exact Option.some.inj (e6.symm.trans e5')
      refine wp_sr (fun vs' s' => vs' = [nw d1, nw d, nw dt, nw de, nw i, nw w, nw x, nw n, nw t, nw e, nw a] ∧ ∃ g7, At p (Nst s1.mem g T' vs mc gc) φ N s' g7 ∧ Up g6 g7 ∧ ∃ u, Der p.env (.ty true (ins v i De 0) (.sort u))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
      · exact cSrt h6 (fun hc => (ih _ hc).sort _ _ _ hG' _ _ d1 _ true h6.dc e6 sD1) fun l s7 g7 h7 u7 l1 l2 => wp_pure ⟨rfl, g7, h7, u7, _, l2⟩
      rintro _ s7 ⟨rfl, g7, h7, u7, ty⟩
      refine cBo h7 (fun hc => (ih _ hc).eq _ _ _ hG' _ _ d1 d _ _ h7.dc (u7.D _ _ e6) ((u6.trans u7).D _ _ e5) sD1 sD) fun w' s8 g8 h8 u8 ok => wp_ite (fun _ => wp_popS ?_) fun q => wp_pure ⟨rfl, g8, h8, (u6.trans u7).trans u8, fun _ => ⟨ty, ok q⟩⟩
      refine wp_seqS (close_wp K.hY K.hS K.hφ h8 vk.symm fun _ s9 g9 h9 u9 => wp_pure ?_)
      exact out_wp K hG h1 h9 fun s10 h10 u10 => wp_pure (Bo.no h10 u10)
    clear h4 h5
    rintro _ s5 ⟨rfl, g6, h5, u6, ok⟩
    refine open_wp K.hY K.hS K.hφ h5 (u6.D _ _ e5) fun u s6 g7 h6 u7 du uf uw => ?_
    rw [hop] at uf
    refine push_wp K (by rw [hss]; omega) h6 ar (by omega) (by rw [hss]; exact Nat.le_refl _) (by omega) (by omega) (by omega) du (by rw [show [nw d, nw dt, nw de, nw i, nw w, nw x, nw n, nw t, nw e, nw a].getD 3 0 = nw i from rfl, nw_shl (by omega)]; exact nw_add _ _) fun s7 h7 ar7 => ?_
    have u47 := (u5.trans u6).trans u7
    obtain ⟨_, be, -, y2, -, y4⟩ := h7.inv.rdBn' hC (k := 5) (T := De) (C := Be) (u47.D _ _ x4')
    obtain ⟨_, bt, -, z2, -, z4⟩ := h7.inv.rdBn' hC (u47.D _ _ w1)
    have up1 : ∀ {n e}, Bd (op ++ vs) n e → Bd (op ++ (vs ++ [u])) n e := fun h => h.mono fun _ h => by rw [← List.append_assoc]; exact List.mem_append_left _ h
    refine wp_ev y2 (wp_ev z2 (wp_pure ⟨i + 1, bt, be, ?_, g7, vs ++ [u], s7.mem, g7, NM.Sh.cons (.fvar u (ins v i Dt 0)) v, Be, Bt, by rw [List.length_append, vk]; rfl, hi, h7, ar7, ?_, y4, unb_succ (T := De) x5, bBe, z4, up1 bBt, fun h => x9 ?_⟩))
    · show [nw i + 1, _, _, _, _, _, _] = _
      rw [show (nw i + 1 : W) = nw (i + 1) from nw_add i 1]
    · rw [← List.append_assoc]; exact Sb.cons sv sD
    · rw [← ins_cons (Sb.cl sv), ← ins_cons (Sb.cl sv)] at h
      by_cases c : ins v i De 0 = ins v i Dt 0
      · exact .chkLam (u := .zero) (opens_ins uw uf (fun l q => List.mem_append_left _ (bBe.2.2 l q)) sv) (opens_ins uw uf bBt.2.2 sv) (fun h => absurd c h) (fun h => absurd c h) h
      · obtain ⟨⟨l, a1⟩, a2⟩ := ok c
        exact .chkLam (opens_ins uw uf (fun l q => List.mem_append_left _ (bBe.2.2 l q)) sv) (opens_ins uw uf bBt.2.2 sv) (fun _ => a1) (fun _ => a2) h
  clear h2
  rintro _ s2 ⟨w, x, rfl, g2, vs, mc, gc, v, Xe, We, vk, -, h2, ar, sv, x4, -, x6, w1, w2, x9⟩
  have sX : Sb (op ++ vs) (ins v n Xe 0) := (x6.mono fun _ h => List.mem_append_left _ h).ins sv
  have sW := w2.ins sv
  refine cA h2 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h2.dec x4 (h2.dec.r.arb ar (by omega) (by omega)) x6.2.1 x6.1) fun s3 g3 bo h3 u3 e3 => wp_popS ?_
  refine cFc h3 (fun hc => (ih _ hc).inf _ _ _ hG' _ _ bo _ true h3.dc e3 sX) fun s4 g4 tb Tb h4 u4 c1 c2 c3 c4 => ?_
  refine par_wp K hG'.cl.cla h4 (c := 68720001056) (by unfold Par; omega) fun s5 h5 _ => wp_popS ?_
  have sT := sX.sub c4 c3
  have hwk : ∀ {m g'}, Nst s1.mem g T' vs mc gc m g' → Arb m g'.D t n v := fun h => h.arb ar (by omega) (by omega)
  refine cBo (P := Tb = ins v n We 0) h5 (fun _ => sc_dm_wp K.ctx K.hY hG'.cl.cla.cls (fun _ _ h => hwk h) _ _ _ w tb 0 We Tb h5.dc ((u3.trans u4).D _ _ w1) c1 (by decide)) fun o s6 g6 h6 u6 ok => wp_popS ?_
  refine wp_sr (fun vs' s' => ∃ o w', vs' = [o, nw tb, nw bo, nw n, nw w', nw x, nw n, nw t, nw e, nw a] ∧ ∃ g7, At p (Nst s1.mem g T' vs mc gc) φ N s' g7 ∧ (o ≠ 0 → Der p.env (.chk E A))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨o, w, rfl, g6, h6, fun q => x9 (by rw [← ok q]; exact .chkOf c2 .cvRefl)⟩
    refine wp_sr (fun vs' s' => ∃ w' g7, vs' = [o, nw tb, nw bo, nw n, nw w', nw x, nw n, nw t, nw e, nw a] ∧ At p (Nst s1.mem g T' vs mc gc) φ N s' g7 ∧ Up g6 g7 ∧ g7.D w' = some (ins v n We 0)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
    · exact cA h6 (sc_inst_wp K.ctx K.hY K.hS hG'.cl.cla K.hφ h6.dec (((u3.trans u4).trans u6).D _ _ w1) (hwk h6.dec.r) w2.2.1 w2.1) fun s7 g7 r h7 u7 e7 => wp_pure ⟨r, g7, rfl, h7, u7, e7⟩
    rintro _ s7 ⟨w', g7, rfl, h7, u7, e7⟩
    exact cBo h7 (fun hc => (ih _ hc).eq _ _ _ hG' _ _ tb w' Tb _ h7.dc ((u6.trans u7).D _ _ c1) e7 sT sW) fun o' s8 g8 h8 u8 ok' => wp_pure ⟨o', w', rfl, g8, h8, fun q => x9 (.chkOf c2 (ok' q))⟩
  clear h2 h3 h4 h5 h6
  rintro _ s7 ⟨o, w, rfl, g7, h7, ok⟩
  refine wp_seqS (close_wp K.hY K.hS K.hφ h7 vk.symm fun _ s8 g8 h8 u8 => wp_pure ?_)
  refine out_wp K hG h1 h8 fun s9 h9 u9 => ?_
  generalize hL : [o, nw tb, nw bo, nw n, nw w, nw x, nw n, nw t, nw e, nw a] = L
  refine wp_sr (fun vs' s' => vs' = L ∧ At p R φ N s' g8) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  rotate_left
  · rintro _ s10 ⟨rfl, h10⟩
    subst hL
    exact wp_pure ⟨g8, h10, u9, ok⟩
  subst hL
  refine wp_ite (fun _ => wp_pure ⟨rfl, h9⟩) fun q => wp_popS ?_
  have ok := ok q
  have ha' := u9.D _ _ ha; have he' := u9.D _ _ he
  refine wp_sr (fun vs' s' => ∃ z, vs' = [z, o, nw tb, nw bo, nw n, nw w, nw x, nw n, nw t, nw e, nw a] ∧ At p R φ N s' g8 ∧ (z ≠ 0 → A.hasFvar = false ∧ ∃ u, Der p.env (.ty true A (.sort u)))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨0, rfl, h9, fun q => absurd rfl q⟩) fun q => ?_
    have hn : ¬ (2290089984 : W) ≤ nw a := fun c => q (by show (if (2290089984 : W) ≤ nw a then (0 : W) else 1) = 0; rw [ite_eq_left c])
    rw [show (2290089984 : W) = nw 2290089984 from rfl, nw_le (by omega) (by omega)] at hn
    have hf : A.hasFvar = false := Bool.eq_false_iff.2 fun q => absurd ((h9.inv.rows.fv _ _ ha').2 q) (by have n3 : N3 = 2290089984 := rfl; omega)
    obtain ⟨z, z1, z2⟩ := sct hC h9 ha'
    refine wp_ev z1 (wp_ev z1 (wp_ite (fun q => wp_pure ⟨_, rfl, h9, fun c => absurd q c⟩) fun q => ?_))
    obtain ⟨r, r1, -, -, S, c1, c2, -⟩ := z2.resolve_left q
    obtain ⟨tg, _, _, _, rr, t1, -, -, -, k1, -⟩ := h9.inv.dec hC c1
    refine wp_ev (by rw [show (z * z >>> (31 : Nat) : W) = nw r from r1]; exact k1) (wp_pure ⟨_, rfl, h9, fun q => ⟨hf, ?_⟩⟩)
    have q : nw tg = 2 := Classical.byContradiction fun c => q (ite_eq_right c)
    obtain rfl := (tgt t1 (by decide)).1 q
    cases rr; exact ⟨_, c2⟩
  clear h9
  rintro _ s9 ⟨z, rfl, h9, hz⟩
  refine wp_ite (fun _ => ?_) fun q => ?_
  · show wp ((Nm.l_tab_put p.C 68720001536 (nw e <<< (32 : Nat) ||| nw a) 1).call _ _) _ _ _
    rw [key]
    exact sckT_put_wp K.hY hc K.hφ h9 ⟨e32, by omega⟩ ⟨an.1, a32⟩ he' ha' ok fun _ s10 h10 => wp_pure ⟨rfl, h10⟩
  · obtain ⟨z1, u, z2⟩ := hz q
    obtain ⟨T, b, rfl⟩ := hlam
    have er := (hA.inv.rows.Rng he).ad
    have hac : (214748366848 : W) + nw e <<< (4 : Nat) = nw (col e + 0) := by
      rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, nw_add]; rfl
    have hl : LeavesSub A (.lam T b) := by
      intro l q; rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar z1] at q; exact nomatch q
    have hf : Fct p.env g8.D (.lam T b) (.ty true (.lam T b) ·) a :=
      ⟨A, ha', .tyChk z1 (bounded_of_rng (by decide) (Nat.le_of_eq sA.1)) z2 ok, hl, sA.1⟩
    show wp ((Nm.l_sc_keep p.C (214748366848 + nw e <<< (4 : Nat)) (nw e) (nw a) (nw a)).call _ _) _ _ _
    rw [hac]
    refine wp_callN h9.clk (fun _ => sc_keep_wp (o := 0) K.hY h9.dec.inv (K.hφ.same h9.dec.ffi) he' ⟨.inl rfl, a32, fun _ _ => hf, fun _ _ c => by omega, fun c => absurd c (by decide), fun c => by omega⟩ (fun c => absurd c (by decide)) a32 fun c => ?_) ?_
    · rcases c with c | ⟨-, -, c⟩ <;> omega
    rintro _ s' hcl ⟨k1, k2, k3⟩
    exact wp_pure ⟨rfl, k1, hc _ _ _ _ h9.r k2, by rw [k3]; exact h9.ffi, hcl⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_chk
