import ConPanqueque.Lift.Checker.ShG11

/-!
# the arguments of an application, from the last one on

`sc_inf1` walks down the spine once and writes the arguments downwards from the end of a piece of 64 places; only longer spines are counted first.  So the
first argument stands somewhere in the piece: **`Ara`** is an array at a multiple of 4 above the top of the stack.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- **The terms `as` at `u`**, which is not below `t`. -/
def Ara (m : W → W) (D : Nat → Option Expr) (t u : Nat) (as : List Expr) : Prop :=
  t % 8 = 0 ∧ 143881404416 ≤ t ∧ t ≤ u ∧ u % 4 = 0 ∧ u + 4 * as.length ≤ 148176371712 ∧ ∀ j (h : j < as.length), D (rd m (u + 4 * j)) = some as[j]

theorem Args.ara {m : W → W} {D : Nat → Option Expr} {t : Nat} {as : List Expr} (h : Args m D t as) : Ara m D t t as :=
  let ⟨h1, h2, h3, h4⟩ := h; ⟨h1, h2, Nat.le_refl _, by omega, h3, h4⟩

theorem Ara.cp {m m' : W → W} {D : Nat → Option Expr} {t u : Nat} {as : List Expr} (h : Ara m D t u as) (e : ∀ k, t ≤ k → k < u + 4 * as.length → m' (nw k) = m (nw k)) : Ara m' D t u as := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun j hj => by rw [rd_congr (by omega) (e _ (by omega) (by omega))]; exact h6 j hj⟩

theorem Nst.ara {m0 mc m : W → W} {g0 gc g : Gs} {vs : List Nat} {t T u : Nat} {as : List Expr} (h : Nst m0 g0 T vs mc gc m g) (hv : Ara mc gc.D t u as) (hb : u + 4 * as.length ≤ T) (ht : T % 8 = 0) : Ara m g.D t u as := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  refine ⟨h1, h2, h3, h4, h5, fun j hj => ?_⟩
  rw [rd_of (m := mc) (by omega) (fun i hi => h.ct i (by omega) (by omega) (by omega)) (by omega)]; exact h.up.D _ _ (h6 j hj)

/-- The last `i - j` of the first `i`. -/
theorem Ara.win {m : W → W} {D : Nat → Option Expr} {t b : Nat} {as : List Expr} (h : Ara m D t b as) {i j : Nat} (hi : i ≤ as.length) (hj : j ≤ i) : Arb m D (b + 4 * j) (i - j) (argV as i) := by
  obtain ⟨h1, h2, h3, h5, h6, h4⟩ := h
  refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, show b + 4 * j + 4 * (i - j - 1 - k) = b + 4 * (i - 1 - k) by omega]
  exact h4 _ _

theorem Ara.ld {C : Ctx} (hC : Dm C) {m : W → W} {D : Nat → Option Expr} {t b : Nat} {as : List Expr} (h : Ara m D t b as) {j : Nat} {a : Expr} (hj : as[j]? = some a) : ld32 C m (nw (b + 4 * j)) = some (nw (rd m (b + 4 * j))) ∧ D (rd m (b + 4 * j)) = some a := by
  obtain ⟨h1, h2, h3, h5, h6, h4⟩ := h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact ⟨ld32_rd hC (by omega) (by omega) (by omega), h4 j hl⟩

/-- The next multiple of 8 but one. -/
theorem round15 {k : Nat} (hk : k < 2 ^ 40) : (nw k + 15 &&& 18446744073709551608 : W) = nw ((k + 15) / 8 * 8) := by
  rw [show (nw k + 15 : W) = nw (k + 15) from nw_add k 15]
  apply nw_eq
  rw [mask8', nw64 (by omega)]

/-- The number of places between two. -/
theorem plcs {u i j : Nat} (h : j ≤ i) (hi : u + 4 * i < 2 ^ 64) : (nw (u + 4 * i) - nw (u + 4 * j) : W) >>> (2 : Nat) = nw (i - j) := by
  rw [nw_sub (by omega) hi]
  apply nw_eq
  rw [BitVec.toNat_ushiftRight, nw64 (by omega), Nat.shiftRight_eq_div_pow]; omega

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

/-- **The loop down the spine.** -/
noncomputable def argL (C : Ctx) (x : List W) : PM σ SR :=
  PM.while (fun x1 _ => some (if x1.getD 0 0 = 4 then 1 else 0))
    (fun x => (if x.getD 4 0 = x.getD 6 0 then (Nm.l_sc_args C (x.getD 8 0) (x.getD 6 0)).call (fun w => PM.pure (SR.brk (x.set 3 (x.getD 6 0 + w <<< (2 : Nat))))) PM.throw else PM.pure (SR.norm x)).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun v => PM.upd (fun m => st32 C m ((x.set 4 (x.getD 4 0 - 4)).getD 4 0) v)
        (PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v => PM.ev (fun s => ld8 C s.mem (((x.set 4 (x.getD 4 0 - 4)).set 1 v).getD 1 0 + 12)) fun v_4 =>
          PM.pure (SR.norm (((x.set 4 (x.getD 4 0 - 4)).set 1 v).set 0 v_4)))) x

theorem argL_wp (K : Kx p φ X) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {F Y : Expr} (he : g.D e = some (.app F Y)) (ht : t + 512 ≤ 148176367616) {f z : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' u w x, At p (Nst s.mem g t [] s'.mem g) φ N s' g → Ara s'.mem g.D t u (Expr.app F Y).getAppArgs → u + 4 * (Expr.app F Y).getAppArgs.length + 64 ≤ 148176367616 →
      Q (.norm [w, x, nw t, nw (u + 4 * (Expr.app F Y).getAppArgs.length), nw u, z, nw t, nw 4, nw e, f]) s') :
    wp (argL p.C [nw 4, nw e, nw t, nw t + 256, nw t + 256, z, nw t, nw 4, nw e, f]) Q X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have e32 := hA.inv.rows.lt32 he
  have hss := hG.ss _ _ hA.r
  generalize hE : Expr.app F Y = E at he hQ ⊢
  -- what is written stands in the piece
  have out : ∀ {s' : St σ}, Inv p s'.mem g → SameF φ s'.ffi → s'.clock ≤ N → (∀ j, j < 2 ^ 64 → ¬ (t ≤ j ∧ j < 148176371712) → s'.mem (nw j) = s.mem (nw j)) → At p (Nst s.mem g t [] s'.mem g) φ N s' g := fun {s'} h1 h2 h3 h4 => by
    have h := Nst.ent (m' := s'.mem) (t' := t) K.hY.fr hC hG hA (fun j a _ c => h4 j a c) (by rw [← hss]; unfold ssp; rw [h4 68719477760 (by decide) (by omega)]) (Nat.le_refl _)
    exact ⟨h.inv, h.r, h2, h3⟩
  rw [show (nw t + 256 : W) = nw (t + 256) from nw_add t 256]
  unfold argL
  refine wp_while (fun vs s' => ∃ k tg x E' ds, vs = [nw tg, nw x, nw t, nw (t + 256), nw (t + 256 - 4 * k), z, nw t, nw 4, nw e, f] ∧ k ≤ 64 ∧ ds.length = k ∧ g.D x = some E' ∧ E.getAppArgs = E'.getAppArgs ++ ds ∧ tg < 256 ∧ (tg = 4 ↔ ∃ F Y, E' = .app F Y) ∧
    Inv p s'.mem g ∧ SameF φ s'.ffi ∧ s'.clock ≤ N ∧ (∀ j, j < 2 ^ 64 → ¬ (t ≤ j ∧ j < t + 256) → s'.mem (nw j) = s.mem (nw j)) ∧ ∀ j (h : j < ds.length), g.D (rd s'.mem (t + 256 - 4 * k + 4 * j)) = some ds[j]) ?_
    ⟨0, 4, e, E, [], rfl, by decide, rfl, he, (List.append_nil _).symm, by decide, ⟨fun _ => ⟨F, Y, hE.symm⟩, fun _ => rfl⟩, hA.inv, hA.ffi, hA.clk, fun _ _ _ => rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rintro _ s1 ⟨k, tg, x, E', ds, rfl, k64, hl, h1, h2, t1, t2, h4, h5, h6, h7, h8⟩
  refine ⟨if nw tg = 4 then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · -- the head is reached
    have n4 : ¬ tg = 4 := fun c => by rw [c, ite_eq_left (show nw 4 = 4 from rfl)] at q; exact absurd q (by decide)
    rw [(args_none (mt t2.2 n4)).1, List.nil_append] at h2
    have := hQ s1 (t + 256 - 4 * k) (nw tg) (nw x) (out h4 h5 h6 fun j a b => h7 j a (by omega)) ⟨tk.1, tk.2.1, by omega, by omega, by rw [h2]; omega, fun j hj => by
      have := h8 j (by rw [← h2]; exact hj)
      rw [this]; exact congrArg some (by simp only [h2])⟩ (by rw [h2]; omega)
    rwa [show t + 256 - 4 * k + 4 * E.getAppArgs.length = t + 256 by rw [h2]; omega] at this
  have t4 : tg = 4 := (tgt t1 (by decide)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
  obtain ⟨F', Y', rfl⟩ := t2.1 t4
  refine wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  · -- more than 64
    refine wp_callN (N := N) (Nat.le_trans (Nat.sub_le _ _) h6) (fun _ => sc_args4_wp (s := s1.dec.dec) (N := N) K.hY K.hφ ⟨h4, ⟨rfl, rfl⟩, h5, Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) h6)⟩ he (by omega) tk.2.1 (by omega)) ?_
    rintro _ s2 - ⟨rfl, b1, b2, b3, b4, b5, b6, -⟩
    refine wp_pure ?_
    have := hQ s2 t (nw tg) (nw x) (out b3 b4 b5 fun j a b => (b6 j a (by omega)).trans (h7 j a (by omega))) ⟨tk.1, tk.2.1, Nat.le_refl _, by omega, by omega, fun j hj => b2 j _ (List.getElem?_eq_getElem hj)⟩ b1
    have e1 : nw t + nw E.getAppArgs.length <<< (2 : Nat) = nw (t + 4 * E.getAppArgs.length) := by rw [nw_shl (by omega), nw_add]
    show Q (.norm [nw tg, nw x, nw t, nw t + nw E.getAppArgs.length <<< (2 : Nat), nw (t + 256 - 4 * k), z, nw t, nw 4, nw e, f]) s2
    have q : nw (t + 256 - 4 * k) = nw t := q
    rw [e1, q]; exact this
  have k63 : k < 64 := Classical.byContradiction fun c => q (by show nw (t + 256 - 4 * k) = nw t; rw [show t + 256 - 4 * k = t by omega])
  obtain ⟨-, a, y, _, r1, r2, -, d1, d2, -, l1, l2⟩ := h4.rdApp hC h1
  have x32 := h4.rows.lt32 h1
  have e2 : nw (t + 256 - 4 * k) - 4 = nw (t + 256 - 4 * (k + 1)) := by rw [show (4 : W) = nw 4 from rfl, nw_sub (by omega) (by omega)]; exact congrArg nw (by omega)
  have wn : ∀ j, j < 2 ^ 64 → ¬ (t ≤ j ∧ j < t + 256) → w32 s1.mem (t + 256 - 4 * (k + 1)) (nw y) (nw j) = s1.mem (nw j) := fun j hj h => w32_ne _ (by omega) hj (by omega)
  have i4 : Inv p (w32 s1.mem (t + 256 - 4 * (k + 1)) (nw y)) g := h4.quiet K.hY.fr hC fun j hj h => wn j hj fun q => h (by unfold Qt; omega)
  obtain ⟨-, a', _, _, r1', -, -, d1', -⟩ := i4.rdApp hC h1
  obtain ⟨tg', j1, j2, j3, -⟩ := i4.tag hC d1'
  refine wp_ev (s := s1.dec) r2 (wp_upd (m := w32 s1.mem (t + 256 - 4 * (k + 1)) (nw y)) (by show st32 p.C s1.mem (nw (t + 256 - 4 * k) - 4) (nw y) = _; rw [e2]; exact st32_w hC _ (by omega) (by omega) (by omega)) (wp_ev r1' (wp_ev j2 (wp_pure
    ⟨k + 1, tg', a', F', Y' :: ds, by rw [← e2]; rfl, by omega, by rw [List.length_cons, hl], d1', by rw [h2, Expr.getAppArgs, List.append_assoc]; rfl, j1, j3, i4, h5, Nat.le_trans (Nat.sub_le _ _) h6, fun j hj h => (wn j hj h).trans (h7 j hj h), fun j hj => ?_⟩))))
  show g.D (rd (w32 s1.mem (t + 256 - 4 * (k + 1)) (nw y)) (t + 256 - 4 * (k + 1) + 4 * j)) = _
  cases j with
  | zero => rw [show t + 256 - 4 * (k + 1) + 4 * 0 = t + 256 - 4 * (k + 1) from rfl, rd_w32_self (by omega) (h4.rows.lt32 d2)]; exact d2
  | succ j =>
    have hj : j < ds.length := by simpa using hj
    rw [rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega), show t + 256 - 4 * (k + 1) + 4 * (j + 1) = t + 256 - 4 * k + 4 * j by omega]
    exact h8 j hj

end

end ConPanqueque.Lift.Sh
