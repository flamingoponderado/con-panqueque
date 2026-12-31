import ConPanqueque.Lift.Trial.GtChk
import ConPanqueque.Lift.Trial.VdBase

/-!
# Trial: an equation is checked

The program's constructors at the level of `Blt`, and **`pg_eqv_wp`**: a return of `pg_eqv` establishes that the two sides have the same value.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A call whose errors go through. -/
theorem callT {f : PM σ W} {κ : W → PM σ SR} {Q : SR → St σ → Prop} {q : W → St σ → Prop} {s : St σ} (h : wp f q X s.dec) (hk : ∀ w s2, q w s2 → wp (κ w) Q X s2) : wp (PM.call f κ PM.throw) Q X s :=
  wp_call (h.imp hk fun _ _ _ x => wp_throw x)

/-- A wrapper around a constructor. -/
theorem retT {f : PM σ W} {q : W → St σ → Prop} {s : St σ} (h : wp f q X s.dec) : wp (PM.call f (fun w => PM.pure (SR.retv w)) PM.throw).retS q X s :=
  wp_retS (wp_call (h.imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x))

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c : W} {F T E Y : Expr}

section
variable [hK : Kept NoW R]
include hK
theorem xo_app_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Fd C Nm.prog (nm [120, 111, 95, 97, 112, 112]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, .app F E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_xo_app G.hctx]
  show wp (Nm.l_xo_app C a b) _ _ _
  dsimp only [Nm.l_xo_app, Nm.s_xo_app]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.app h1 h2)
theorem xo_lam_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Fd C Nm.prog (nm [120, 111, 95, 108, 97, 109]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, .lam F E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_xo_lam G.hctx]
  show wp (Nm.l_xo_lam C a b) _ _ _
  dsimp only [Nm.l_xo_lam, Nm.s_xo_lam]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.lam h1 h2)
theorem xo_pi_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Fd C Nm.prog (nm [120, 111, 95, 112, 105]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, .forallE F E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_xo_pi G.hctx]
  show wp (Nm.l_xo_pi C a b) _ _ _
  dsimp only [Nm.l_xo_pi, Nm.s_xo_pi]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.pi h1 h2)
theorem xo_bvar0_wp (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [120, 111, 95, 98, 118, 97, 114]) [0]) (fun w s2 => Blt V Z R Q0 P ((w, .bvar 0) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_xo_bvar G.hctx]
  show wp (Nm.l_xo_bvar C 0) _ _ _
  dsimp only [Nm.l_xo_bvar, Nm.s_xo_bvar]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.bvar (i := 0) (by decide))
theorem xo_sort0_wp (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [120, 111, 95, 115, 111, 114, 116]) [0]) (fun w s2 => Blt V Z R Q0 P ((w, .sort .zero) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_xo_sort G.hctx]
  show wp (Nm.l_xo_sort C 0) _ _ _
  dsimp only [Nm.l_xo_sort, Nm.s_xo_sort]
  rw [Fd_ndmk G.hctx]; exact retT h.dec.sort0
theorem xo_fvar_wp (h : Blt V Z R Q0 P L s') {i : Nat} (hi : i < 2 ^ 32) (h1 : (b, T) ∈ L) : wp (Fd C Nm.prog (nm [120, 111, 95, 102, 118, 97, 114]) [nw i, b]) (fun w s2 => Blt V Z R Q0 P ((w, .fvar i T) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_xo_fvar G.hctx]
  show wp (Nm.l_xo_fvar C (nw i) b) _ _ _
  dsimp only [Nm.l_xo_fvar, Nm.s_xo_fvar]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun _ => ?_
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.fvar hi h1)
end

/-! ### The arrays of the closing -/

theorem XoT.kept {Z : W → Prop} (hz : ∀ q, Z q → ¬ XoO q) : Kept Z (XoT (G := G)) := ⟨fun _ _ h hr => hr.imp fun _ t => T64.Map64.frame (layXO G.hA) t fun q hq => by
  have := ownXO hq
  exact h.mem q (fun x => by have := qu_num x; omega) (fun x => hz q x hq) (by unfold AreaG; omega)⟩

theorem RAr.keptZ {Z : W → Prop} {p : W} {tw : List W} (h1 : 300647710720 ≤ p.toNat) (h2 : p.toNat + 4 * tw.length ≤ 302795194368) (h4 : p.toNat % 4 = 0) (hz : ∀ q : W, p.toNat ≤ q.toNat + 4 → q.toNat < p.toNat + 4 * tw.length → ¬ Z q) :
    Kept Z (RAr (G := G) p tw) := ⟨fun Q Q' h hr j x hx => by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  have e := slot4_toNat (b := p) (j := j) (n := tw.length) (by omega) (by omega)
  have a8 := align8_toNat (slot4 p j)
  exact (ld32_congr (by omega) (h.mem _ (fun q => by
    unfold QuW at q
    rcases q with q | q | q | q | q
    · have q := q.1; unfold NW at q; omega
    · have := q.num'; omega
    · omega
    · omega
    · omega) (hz _ (by omega) (by omega)) (by unfold AreaG; omega))).trans (hr j x hx)⟩

/-- The words of the copy of the types. -/
def DmW (q : W) : Prop := 300648013824 ≤ q.toNat ∧ q.toNat < 300648014080

/-- The words of the check of an equation. -/
def EqW (q : W) : Prop := GcW q ∨ XaW q ∨ DmW q

theorem GcW.num {q : W} (h : GcW q) : ¬ XoO q ∧ ¬ (300647710720 ≤ q.toNat ∧ q.toNat < 302795194368) := by
  have : q.toNat = 68719478888 ∨ q.toNat < 68719476736 ∨ (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨ (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) ∨
      q.toNat = 68719483224 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478160 ∨ (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) := by
    rcases h with (h | (h | h) | h) | h
    · have := h.num; omega
    · have := rwOwn_num h; omega
    · have := pnOwn_num h; omega
    · omega
    · subst h; exact .inl rfl
  exact ⟨fun x => by have := ownXO x; omega, by omega⟩

/-- **One more word of the copy.** -/
theorem Blt.push [hK : Kept DmW R] (hz : ∀ q, DmW q → Z q) {xs : List W} (h : Blt V Z (And2 (And2 R (RAr 300648013824 xs)) XoT) Q0 P L s') (hx : xs.length < 64) {T : Expr} (hw : (a, T) ∈ L) :
    ∃ m', st32 C s'.mem (300648013824 + nw xs.length <<< (2 : Nat)) a = some m' ∧ Blt V Z (And2 (And2 R (RAr 300648013824 (xs ++ [a]))) XoT) Q0 P L { s' with mem := m' } := by
  have pe : (300648013824 : W).toNat = 300648013824 := rfl
  have se : ∀ j, j ≤ 64 → (slot4 300648013824 j).toNat = 300648013824 + 4 * j := fun j hj => by rw [slot4_toNat (n := 64) (by decide) hj, pe]
  have e0 := se xs.length (by omega)
  have a8 := align8_toNat (slot4 300648013824 xs.length)
  rw [slot4_shl]
  obtain ⟨m', m1, m2, m3, m4⟩ := st32_frame (C := C) (m := s'.mem) (a := slot4 300648013824 xs.length) a (by omega) (G.hA _ (by omega) (by omega) (by omega))
  refine ⟨m', m1, ?_⟩
  have lt := h.lt hw
  obtain ⟨g1, sg, Q, hq, h1, ⟨⟨r1, r2⟩, r3⟩, h2⟩ := h
  have hd : ∀ q, ¬ DmW q → m' q = s'.mem q := fun q hq => m4 q fun x => hq (by subst x; unfold DmW; omega)
  obtain ⟨Q', q1, -, -⟩ := Q.scr (Z := DmW) (s' := { s' with mem := m' }) (.refl _) hd fun q hq => .inl (by unfold DmW at hq; unfold RkW; omega)
  have kx : Kept DmW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; unfold DmW at x; omega
  refine ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨⟨hK.keep _ _ q1 r1, fun j x hj => ?_⟩, kx.keep _ _ q1 r3⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  show ld32 C m' _ = _
  by_cases c : j < xs.length
  · rw [List.getElem?_append_left c] at hj
    have := se j (by omega)
    rw [m3 _ (by omega) (fun x => by rw [x] at this; omega)]
    exact r2 j x hj
  · have hl := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_append, List.length_singleton] at hl
    obtain rfl : j = xs.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    obtain rfl : a = x := Option.some.inj hj
    rw [m2, lo32_small lt]

theorem xo_close_wp' (hK : Kept XaW R) (hz : ∀ q, XaW q → Z q) {tag p e N : W} {mk : Expr → Expr → Expr} (ht : BiTag tag mk) {i : Nat} {tw : List W} {tys : List Expr} {body : Expr} (hN : N = nw tys.length) (hl : tw.length = tys.length) (hin : i + tys.length ≤ 2 ^ 30)
    (hR : ∀ g s Q, R g s Q → RAr p tw g s Q) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (e, body) ∈ L) (hty : ∀ q ∈ tw.zip tys, q ∈ L) :
    wp (Fd C Nm.prog (nm [120, 111, 95, 99, 108, 111, 115, 101]) [tag, p, N, nw i, e]) (fun w s2 => Blt V Z (And2 R XoT) Q0 P ((w, closeR mk i body 0 tys) :: L) s2) X s' := by
  subst hN
  unfold Fd; rw [Nm.F_xo_close G.hctx]
  exact xo_close_wp hz ht hl hin hR h hb hty

/-- `L` holds the types of the variables, as the entries `i ..` of the array `tw`. -/
def VtyL (L : List (W × Expr)) (tw : List W) (i : Nat) (tys : List Expr) : Prop := ∀ k (h : k < tys.length), ∃ x, tw[i + k]? = some x ∧ (x, tys[k]) ∈ L

set_option maxRecDepth 8000 in
/-- **`pg_eqv`**: `a` and `b`, of the type `T`, have the same value at every valuation of the variables. -/
theorem pg_eqv_wp (Y : Gy G) [hK : Kept EqW R] (hz : ∀ q, EqW q → Z q) {tw : List W} (hR : ∀ g s Q, R g s Q → RAr 300648014080 tw g s Q) (h : Blt V Z (And2 R XoT) Q0 P L s') {i : Nat} {tys : List Expr} {tT A E : Expr} {t a b : W}
    (hty : VtyL L tw i tys) (hn : tys.length < 60) (hi : i < 60) (ht : (t, tT) ∈ L) (ha : (a, A) ∈ L) (hb : (b, E) ∈ L) (sT : NM.ScT i tys) (c1 : NM.Sco (i + tys.length) tT) (c2 : NM.Sco (i + tys.length) A) (c3 : NM.Sco (i + tys.length) E) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 101, 113, 118]) [nw i, nw tys.length, t, a, b]) (fun _ s2 => Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ NM.EqT m.M i tys A E) L s2) X s' := by
  have kD : Kept DmW R := hK.sub fun _ x => .inr (.inr x)
  have kX : Kept XaW R := hK.sub fun _ x => .inr (.inl x)
  have kG : Kept GcW R := hK.sub fun _ x => .inl x
  have kN : Kept NoW R := hK.no
  have zD : ∀ q, DmW q → Z q := fun q x => hz q (.inr (.inr x))
  have zX : ∀ q, XaW q → Z q := fun q x => hz q (.inr (.inl x))
  have zG : ∀ q, GcW q → Z q := fun q x => hz q (.inl x)
  have kA : ∀ xs : List W, xs.length ≤ 64 → Kept XaW (RAr (G := G) 300648013824 xs) := fun xs hx => RAr.kept (by decide) (by rw [show (300648013824 : W).toNat = 300648013824 from rfl]; omega) (by decide)
  have se : ∀ j, j ≤ 128 → (slot4 300648014080 j).toNat = 300648014080 + 4 * j := fun j hj => by rw [slot4_toNat (n := 128) (by decide) hj]; rfl
  unfold Fd; rw [Nm.F_pg_eqv G.hctx]
  show wp (Nm.l_pg_eqv C _ _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_eqv, Nm.s_pg_eqv]
  -- the copy of the types
  have h0 : Blt V Z (And2 (And2 R (RAr 300648013824 [])) XoT) Q0 P L s' := h.re fun _ _ q => ⟨⟨q.1, fun j x e => by simp at e⟩, q.2⟩
  refine wp_retS (wp_seqI (fun vs s2 => ∃ xs : List W, xs.length = tys.length ∧ (∀ q ∈ xs.zip tys, q ∈ L) ∧ vs = [nw tys.length, nw i, nw tys.length, t, a, b] ∧ Blt V Z (And2 (And2 R (RAr 300648013824 xs)) XoT) Q0 P L s2)
    (Txt.wp_for (fun j vs s2 => ∃ xs : List W, xs.length = j ∧ j ≤ tys.length ∧ (∀ q ∈ xs.zip tys, q ∈ L) ∧ vs = [nw j, nw i, nw tys.length, t, a, b] ∧ Blt V Z (And2 (And2 R (RAr 300648013824 xs)) XoT) Q0 P L s2) tys.length (by omega) ?_ ?_ ?_
      ⟨[], rfl, Nat.zero_le _, fun q hq => by simp at hq, rfl, h0⟩) ?_)
  · rintro j _ s2 ⟨xs, -, -, -, rfl, -⟩; rfl
  · rintro j _ s2 hj ⟨xs, rfl, -, hx, rfl, h2⟩
    have := kA xs (by omega)
    obtain ⟨x, x1, x2⟩ := hty xs.length hj
    nrm
    rw [nw_add i, slot4_shl]
    have r1 : ld32 C s2.dec.mem (slot4 300648014080 (i + xs.length)) = some x := by
      obtain ⟨_, _, Q, -, -, ⟨⟨r0, -⟩, -⟩, -⟩ := h2
      exact hR _ _ _ r0 _ x x1
    obtain ⟨m', m1, m2⟩ := h2.dec.push zD (by omega) x2
    refine wp_ev r1 (wp_upd m1 (wp_pure ⟨xs ++ [x], by simp, by omega, fun q hq => ?_, ?_, m2⟩))
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
      obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 hk
      by_cases c : k < xs.length
      · rw [List.getElem?_append_left c] at k1
        exact hx _ (List.mem_iff_getElem?.2 ⟨k, List.getElem?_zip_eq_some.2 ⟨k1, k2⟩⟩)
      · have hl := (List.getElem?_eq_some_iff.mp k1).1
        rw [List.length_append, List.length_singleton] at hl
        obtain rfl : k = xs.length := by omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at k1
        obtain ⟨q1, q2⟩ := q
        obtain rfl : x = q1 := Option.some.inj k1
        obtain ⟨_, k2⟩ := List.getElem?_eq_some_iff.mp k2
        obtain rfl : tys[xs.length] = q2 := k2
        exact x2
    · show [nw xs.length + 1, _, _, _, _, _] = _
      rw [show nw xs.length + 1 = nw (xs.length + 1) from nw_add _ 1]
  · rintro _ s2 ⟨xs, h1, -, h2, h3, h4⟩; exact ⟨xs, h1, h2, h3, h4⟩
  rintro _ s2 ⟨xs, hxl, hx, rfl, h1⟩
  have k1 := kA xs (by omega)
  -- the statement
  nrm
  refine callT (xo_sort0_wp h1.dec) fun w1 s3 h2 => wp_popS ?_
  refine callT (xo_pi_wp h2.dec (.tail _ ht) (.head _)) fun w2 s4 h3 => ?_
  rw [← hxl]
  obtain ⟨m', m1, h4⟩ := h3.push zD (by omega) (.head _)
  refine wp_upd m1 (wp_popS ?_)
  have k2 := kA (xs ++ [w2]) (by rw [List.length_append]; simp; omega)
  rw [nw_add, hxl]
  refine callT (xo_fvar_wp h4.dec (i := i + tys.length) (by omega) (.head _)) fun w3 s5 h5 => wp_popS ?_
  refine callT (xo_app_wp h5.dec (.head _) (.tail _ (.tail _ (.tail _ ha)))) fun w4 s6 h6 => wp_popS ?_
  refine callT (xo_app_wp h6.dec (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ hb))))) fun w5 s7 h7 => wp_popS ?_
  refine callT (xo_pi_wp h7.dec (.tail _ (.head _)) (.head _)) fun w6 s8 h8 => wp_popS ?_
  have eN : nw tys.length + 1 = nw (tys ++ [Expr.forallE tT (.sort .zero)]).length := by rw [List.length_append]; exact nw_add _ 1
  have eL : (xs ++ [w2]).length = (tys ++ [Expr.forallE tT (.sort .zero)]).length := by simp [hxl]
  have eI : i + (tys ++ [Expr.forallE tT (.sort .zero)]).length ≤ 2 ^ 30 := by simp; omega
  have eZ : ∀ {L' : List (W × Expr)}, (∀ p ∈ L, p ∈ L') → (w2, Expr.forallE tT (.sort .zero)) ∈ L' → ∀ q ∈ (xs ++ [w2]).zip (tys ++ [Expr.forallE tT (.sort .zero)]), q ∈ L' := fun i1 i2 q hq => by
    rw [List.zip_append hxl] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact i1 _ (hx q hq)
    · obtain rfl : q = _ := by simpa using hq
      exact i2
  refine callT (xo_close_wp' inferInstance zX (.inl ⟨rfl, rfl⟩) eN eL eI (fun _ _ _ q => q.2) h8.dec (.head _) (eZ (fun p hp => by simp [hp]) (by simp))) fun w7 s9 h9 => wp_popS ?_
  -- the proof
  refine callT (xo_bvar0_wp h9.dec) fun w8 s10 h10 => wp_popS ?_
  refine callT (xo_lam_wp h10.dec (F := .app (.fvar (i + tys.length) (.forallE tT (.sort .zero))) A) (by simp) (.head _)) fun w9 s11 h11 => wp_popS ?_
  refine callT (xo_close_wp' inferInstance zX (.inr ⟨rfl, rfl⟩) eN eL eI (fun _ _ _ q => q.2) h11.dec (.head _) (eZ (fun p hp => by simp [hp]) (by simp))) fun w10 s12 h12 => wp_popS ?_
  -- the check
  have kT : Kept GcW (XoT (G := G)) := XoT.kept fun q x => x.num.1
  have h13 : Blt V Z (And2 R XoT) Q0 P _ s12 := h12.re fun _ _ q => ⟨q.1.1, q.2⟩
  unfold Fd; rw [Nm.F_pg_check G.hctx]
  refine callT (pg_check_wp Y zG h13.dec (stmt := NM.leibStmt i tys tT A E) (by rw [NM.leibStmt, ← closeR_tele0]; simp [NM.leibBody]) (.head _)) fun w s14 ⟨c0, h14⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_pure ?_
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h14
  refine ⟨g1, sg, Q, hq.mono fun m _ q => ⟨q.1, fun φ σ hf => ?_⟩, h1, hr, fun p hp => h2 p (by simp [hp])⟩
  exact NM.leib (q.2 w0) (Model.fvarsBelow_zero_of_hasFvar (c0 w0).nofvar) sT c1 c2 c3 φ hf
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pg_eqv_wp
