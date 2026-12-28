import ConPanqueque.Lift.Trial.BkMp
import ConPanqueque.Lift.Trial.BkDp

/-!
# Trial: names and holes that occur in a term

**`occF`**: `mentionsAnyConst` and `nestOcc` in one definition.  **`Kx.mentions`**: `xo_mentions` = `mentionsAnyConst`.
**`Kx.nestOccW`**: `xo_nest_occ` = `nestOcc`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- What occurs: a constant of `names`; without `r`, also under an annotation and as the structure of a projection; with
`r = (lo, hi)`, the variables from `lo` below `hi`. -/
def occF (names : List Name) (r : Option (Nat × Nat)) : Expr → Bool
  | .bvar _ => false
  | .sort _ => false
  | .lit _ => false
  | .const n _ => names.contains n
  | .fvar i T => match r with
    | none => occF names none T
    | some (lo, hi) => decide (lo ≤ i ∧ i < hi)
  | .app f a => occF names r f || occF names r a
  | .lam f a => occF names r f || occF names r a
  | .forallE f a => occF names r f || occF names r a
  | .letE f a b => occF names r f || occF names r a || occF names r b
  | .proj S _ e => (r.isNone && names.contains S) || occF names r e

theorem occF_none (names : List Name) : ∀ t : Expr, occF names none t = t.mentionsAnyConst names := by
  intro t
  induction t with
  | bvar | sort | lit | const => rfl
  | fvar i T ih => rw [occF, Expr.mentionsAnyConst]; exact ih
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 => rw [occF, Expr.mentionsAnyConst, h1, h2]
  | letE f a b h1 h2 h3 => rw [occF, Expr.mentionsAnyConst, h1, h2, h3]
  | proj S i e h1 => rw [occF, Expr.mentionsAnyConst, h1]; rfl

theorem occF_some (names : List Name) (lo hi : Nat) : ∀ t : Expr, occF names (some (lo, hi)) t = t.nestOcc names lo hi := by
  intro t
  induction t with
  | bvar | sort | lit | const | fvar => rfl
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 => rw [occF, Expr.nestOcc, h1, h2]
  | letE f a b h1 h2 h3 => rw [occF, Expr.nestOcc, h1, h2, h3]
  | proj S i e h1 => rw [occF, Expr.nestOcc, h1]; rfl

theorem occF_kd {names : List Name} {r : Option (Nat × Nat)} {t F Y : Expr} {o : Option Expr} (h : kdE t = some (F, Y, o)) : occF names r t = (occF names r F || occF names r Y || o.elim false (occF names r)) := by
  cases t <;> simp only [kdE, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals (obtain ⟨rfl, rfl, rfl⟩ := h; simp [occF])

/-- An answer: 1 or 0. -/
def obw (b : Bool) : W := if b then 1 else 0

theorem obw0 {b : Bool} : obw b = 0 ↔ b = false := by cases b <;> decide

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- An array of names, or none. -/
def Kx.Nm0 (x : Kx V G g0 s) (p : W) (names : List Name) : Prop := names = [] ∨ x.Nma p names

theorem Kx.Le.nm0 {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {names : List Name} (hd : x.Nm0 p names) (hk : x.top ≤ k) : y.Nm0 p names := hd.imp_right fun q => h.nma q hk

/-- **The parameters of the walk**: the names' array, the range, the kind; and the notes made so far. -/
structure Kx.Oc (x : Kx V G g0 s) (names : List Name) (r : Option (Nat × Nat)) : Prop where
  nm : ∃ q : W, s.mem 68719478288 = q ∧ s.mem 68719478296 = nw names.length ∧ x.Nm0 q names
  md : s.mem 68719478312 = match r with | none => 0 | some _ => 1
  rg : ∀ lo hi, r = some (lo, hi) → (lo < 2 ^ 32 ∧ lo ≤ hi ∧ hi - lo < 2 ^ 32) ∧ s.mem 68719478304 = nw lo ||| nw (hi - lo) <<< (32 : Nat)
  mm : ∃ f, T64.Map64 C s.mem tXO.d tXO.p tXO.cap f ∧ ∀ K, f K ≠ 0 → ∃ N t, K = N ||| 5764607523034234880 ∧ N.toNat < 2 ^ 32 ∧ x.D N t ∧ f K = obw (occF names r t) + 1

theorem Kx.Oc.still {names : List Name} {r : Option (Nat × Nat)} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Oc names r) (hl : x.Le x.top NoW y) (hm : s'.mem = s.mem) : y.Oc names r := by
  obtain ⟨q, q1, q2, q3⟩ := h.nm
  obtain ⟨f, f1, f2⟩ := h.mm
  refine ⟨⟨q, by rw [hm]; exact q1, by rw [hm]; exact q2, hl.nm0 q3 (Nat.le_refl _)⟩, by rw [hm]; exact h.md, by rw [hm]; exact h.rg, f, by rw [hm]; exact f1, fun K hK => ?_⟩
  obtain ⟨N, t, k1, k2, k3, k4⟩ := f2 K hK
  exact ⟨N, t, k1, k2, hl.den k3, k4⟩

theorem ocK {N : W} (h : N.toNat < 2 ^ 32) : (N ||| 5764607523034234880 : W).toNat = 5764607523034234880 + N.toNat := by
  rw [BitVec.toNat_or, Nat.or_comm, show (5764607523034234880 : W).toNat = 2 ^ 60 * 5 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

set_option maxRecDepth 20000 in
/-- **`xo_occ_name`.** -/
theorem Kx.Oc.occName {x : Kx V G g0 s} {names : List Name} {r : Option (Nat × Nat)} (h : x.Oc names r) {c : W} {n : Name} (hc : x.Nm c n) : wp (Nm.l_xo_occ_name C c) (x.Rd fun w => w = obw (names.contains n)) X s := by
  obtain ⟨q, q1, q2, q3⟩ := h.nm
  have hnl : names.length < 2 ^ 32 := by
    rcases q3 with rfl | q3
    · decide
    · have := q3.1.2.1; have := q3.1.2.2; have := x.th; omega
  have dm : ∀ a : W, a.toNat % 8 = 0 ∧ 68719477248 ≤ a.toNat ∧ a.toNat < 68719478336 → ld64 C s.mem a = some (s.mem a) := fun a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  dsimp only [Nm.l_xo_occ_name, Nm.s_xo_occ_name]
  refine wp_ev ((dm _ (by decide)).trans (congrArg some q1)) (wp_ev ((dm _ (by decide)).trans (congrArg some q2)) (wp_retS (wp_seqS ?_)))
  refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ i, i ≤ names.length ∧ vs = [nw i, nw names.length, q, c] ∧ ∀ j (hj : j < names.length), j < i → names[j] ≠ n) ?_ ⟨⟨rfl, rfl⟩, 0, Nat.zero_le _, rfl, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩
  rintro vs s1 ⟨⟨m1, m2⟩, i, hi, rfl, hp⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < names.length := fun h => if1.1 z ((nw_ltI (by omega) (by omega)).2 h)
    have : names.contains n = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      intro hm
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      exact hp j hj (by omega) e
    show wp _ _ _ _
    exact wp_pure ⟨by rw [this]; rfl, m1, m2⟩
  · have hlt : i < names.length := (nw_ltI (by omega) (by omega)).1 (Classical.not_not.1 fun q => z (if1.2 q))
    obtain ⟨w, w1, w2⟩ := (q3.resolve_left fun q => by rw [q] at hlt; exact absurd hlt (Nat.not_lt_zero _)).2 i hlt
    show wp (PM.ev (fun s => ld32 C s.mem (ad4 q i)) _) _ _ _
    refine wp_ev (a := w) (by show ld32 C s1.mem _ = _; rw [m1]; exact w1) (wp_ite (fun e => wp_pure ?_) fun e => wp_pure ?_)
    · have e : w = c := e
      have : names[i] = n := (x.nm_iff w2 hc).1 e
      refine ⟨?_, m1, m2⟩
      rw [show names.contains n = true from List.contains_iff_mem.2 (this ▸ List.getElem_mem hlt)]; rfl
    · refine ⟨⟨m1, m2⟩, i + 1, hlt, ?_, fun j hj hji => ?_⟩
      · show [nw i + 1, _, _, _] = _
        rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl]
      · by_cases c' : j = i
        · subst c'; exact fun q' => e ((x.nm_iff w2 hc).2 q')
        · exact hp j hj (by omega)

/-- **A note.** -/
theorem Kx.Oc.put {x : Kx V G g0 s} {names : List Name} {r : Option (Nat × Nat)} (h : x.Oc names r) {N : W} {t : Expr} (hd : x.D N t) :
    wp (Nm.l_tab_put C 68719482176 (N ||| 5764607523034234880) (obw (occF names r t) + 1)) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Oc names r) X s := by
  have hN : N.toNat < 2 ^ 32 := (x.pis_lt t hd).2
  have K0 : (N ||| 5764607523034234880 : W) ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [ocK hN, show (0 : W).toNat = 0 from rfl] at this; omega
  obtain ⟨q, q1, q2, q3⟩ := h.nm
  obtain ⟨f, f1, f2⟩ := h.mm
  refine (x.note f1 (v := obw (occF names r t) + 1) K0).imp (fun _ s2 ⟨y, y1, y2, y3, y4⟩ => ⟨y, y1, y2, ?_⟩) fun _ _ _ q => q
  have c : ∀ q : W, 68719478272 ≤ q.toNat ∧ q.toNat < 68719478336 → s2.mem q = s.mem q := fun q hq => y4 q fun h => by have := ownXO h; omega
  have ev : lo32 (obw (occF names r t) + 1) = obw (occF names r t) + 1 := by cases occF names r t <;> rfl
  refine ⟨⟨q, (c _ (by decide)).trans q1, (c _ (by decide)).trans q2, (y1 x.top).nm0 q3 (Nat.le_refl _)⟩, (c _ (by decide)).trans h.md, fun lo hi e => ?_, _, y3, fun K hK => ?_⟩
  · obtain ⟨a, e⟩ := h.rg lo hi e
    exact ⟨a, (c _ (by decide)).trans e⟩
  · unfold T64.fset at hK ⊢
    by_cases e : K = N ||| 5764607523034234880
    · rw [ite_eq_left e, ev]
      exact ⟨N, t, e, hN, (y1 0).den hd, rfl⟩
    · rw [ite_eq_right e] at hK ⊢
      obtain ⟨N', t', k1, k2, k3, k4⟩ := f2 K hK
      exact ⟨N', t', k1, k2, (y1 0).den k3, k4⟩

/-- What the walk leaves. -/
def Kx.OcP (x : Kx V G g0 s) (names : List Name) (r : Option (Nat × Nat)) (t : Expr) (w : W) (s' : St σ) : Prop := w = obw (occF names r t) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Oc names r

theorem lohi {lo hi : Nat} (h1 : lo < 2 ^ 32) (h2 : hi < 2 ^ 32) : (nw lo ||| nw hi <<< (32 : Nat)) &&& 4294967295 = nw lo ∧ (nw lo ||| nw hi <<< (32 : Nat)) >>> (32 : Nat) = nw hi := by
  have e : (nw lo ||| nw hi <<< (32 : Nat)).toNat = 2 ^ 32 * hi + lo := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, nw_toNat h1, nw_toNat h2, Nat.or_comm, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h1]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat h1]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, nw_toNat h2]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem occGo_wp {names : List Name} {r : Option (Nat × Nat)} : ∀ (n : Nat) {s : St σ} (x : Kx V G g0 s) {N : W} {t : Expr}, N.toNat = n → x.D N t → x.Oc names r → wp (Fd C Nm.prog (nm [120, 111, 95, 111, 99, 99, 95, 103, 111]) [N]) (x.OcP names r t) X s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s x N t hn hd hM
    -- a part
    have sub : ∀ {s1 : St σ} (y : Kx V G g0 s1) {M : W} {u : Expr} {α : Type} {κ : W → PM σ α} {Q : α → St σ → Prop}, M.toNat < n → y.D M u → y.Oc names r →
        (∀ s2 (z : Kx V G g0 s2), (∀ k, y.Le k NoW z) → z.top = y.top → z.Oc names r → wp (κ (obw (occF names r u))) Q X s2) → wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 111, 99, 99, 95, 103, 111]) [M]) κ PM.throw) Q X s1 := fun y M u α κ Q hM hu hy hk =>
      wp_call ((ih _ hM y.dec rfl ((y.le_dec (k := 0) (Z := NoW)).den hu) (hy.still y.le_dec rfl)).imp (fun w s2 ⟨e, z, z1, z2, z3⟩ => by subst e; exact hk s2 z (fun k => y.le_dec.trans (z1 k) (Nat.le_refl _)) z2 z3) fun _ _ _ q => wp_throw q)
    have hN : N.toNat < 2 ^ 32 := (x.pis_lt t hd).2
    have K0 : (N ||| 5764607523034234880 : W) ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [ocK hN, show (0 : W).toNat = 0 from rfl] at this; omega
    have dm : ∀ (m : W → W) (a : W), a.toNat % 8 = 0 ∧ 68719477248 ≤ a.toNat ∧ a.toNat < 68719478336 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
    -- the memo is asked
    have ask : ∀ {κ : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ s2, x.OcP names r t (obw (occF names r t)) s2 → wp (κ (obw (occF names r t) + 1)) Q X s2) → (∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → y.Oc names r → wp (κ 0) Q X s2) →
        wp (PM.call (Nm.l_tab_get C 68719482176 (N ||| 5764607523034234880)) κ PM.throw) Q X s := fun {κ Q} h1 h2 => by
      obtain ⟨f, f1, f2⟩ := hM.mm
      refine wp_call ((T64.tab_get_wp (s := s.dec) (layXO G.hA) f1 K0).imp (fun w s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ q => wp_throw q)
      have ey : ∀ k, x.Le k NoW (x.still e2 e3) := fun k => x.le_still e2 e3
      have yM := hM.still (ey _) e2
      by_cases w0 : w = 0
      · subst w0; exact h2 s2 _ ey rfl yM
      · subst e1
        obtain ⟨N', t', k1, k2, k3, k4⟩ := f2 _ w0
        have e : N' = N := BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat k1; rw [ocK hN, ocK k2] at this; omega)
        subst e
        obtain rfl := Den.uniq k3 hd
        rw [k4]
        exact h1 s2 ⟨rfl, _, ey, rfl, yM⟩
    have obz : obw (occF names r t) + 1 ≠ 0 ∧ obw (occF names r t) + 1 - 1 = obw (occF names r t) := by cases occF names r t <;> decide
    unfold Fd
    rw [Nm.F_xo_occ_go G.hctx]
    show wp (Nm.l_xo_occ_go C N) _ _ _
    dsimp only [Nm.l_xo_occ_go, Nm.s_xo_occ_go]
    have leaf : occF names r t = false → x.OcP names r t 0 s := fun e => ⟨by rw [e]; rfl, x, fun _ => .refl _, rfl, hM⟩
    -- the node has parts
    have big : ∀ {tg : W} {M13 : List W → PM σ SR} {M3 : PM σ W} {κ : List W → W → PM σ SR}, tg ≠ 3 → (tg < 4 → False) → (8 ≤ tg → tg < 12 → False) → tg ≠ 13 → ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg →
        (∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → y.Oc names r → wp (κ [tg, N] 0)
          (fun o s3 => o = .norm [obw (occF names r t), 0, N ||| 5764607523034234880, tg, N] ∧ ∃ z : Kx V G g0 s3, (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ z.Oc names r) X s2) →
        wp (PM.ev (fun x => ld8 C x.mem (N <<< (4 : Nat) + 12)) fun v => if v = 3 then M3 else if v < 4 then PM.pure 0 else ((if 8 ≤ v then if v < 12 then PM.pure (SR.retv 0) else PM.pure (SR.norm [v, N]) else PM.pure (SR.norm [v, N])).seqS fun x =>
          if x.getD 0 0 = 13 then M13 x else PM.popS List.tail ((Nm.l_tab_get C 68719482176 (x.getD 1 0 ||| 5764607523034234880)).call (fun w => if w = 0 then PM.popS (fun vs => vs.tail.tail) ((κ x w).seqS fun x =>
            ((Nm.l_tab_put C 68719482176 (x.getD 2 0) (x.getD 0 0 + 1)).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) else PM.pure (SR.retv (w - 1))) PM.throw)).retS)
          (x.OcP names r t) X s := fun {tg M13 M3 κ} t0 t1 t2 t3 r1 hk => by
      refine wp_ev r1 (wp_ite (fun q => absurd q t0) fun _ => wp_ite (fun q => (t1 q).elim) fun _ => wp_retS (wp_seqS ?_))
      refine (?_ : wp _ (fun r s' => r = .norm [tg, N] ∧ s' = s) X s).imp ?_ fun _ _ _ q => q
      · refine wp_ite (fun q => wp_ite (fun q' => (t2 q q').elim) fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩
      rintro _ s' ⟨rfl, rfl⟩
      refine wp_ite (fun q => absurd q t3) fun _ => wp_popS (ask (fun s2 h => wp_ite (fun q => absurd q obz.1) fun _ => wp_pure ?_) fun s2 y y1 y2 y3 => wp_ite (fun _ => ?_) fun q => absurd rfl q)
      · show x.OcP names r t (obw (occF names r t) + 1 - 1) s2
        rw [obz.2]; exact h
      refine wp_popS (wp_seqS ((hk s2 y y1 y2 y3).imp ?_ fun _ _ _ q => q))
      rintro _ s3 ⟨rfl, z, z1, z2, z3⟩
      refine wp_seqS (wp_call (((z3.still (y := z.dec) z.le_dec rfl).put ((z1 0).trans z.le_dec (Nat.le_refl _) |>.den hd)).imp (fun _ s4 ⟨u, u1, u2, u3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q))
      exact ⟨rfl, u, fun k => ((z1 k).trans z.le_dec (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _), u2.trans z2, u3⟩
    cases hk : kdE t with
    | some q =>
      obtain ⟨F, Y, o⟩ := q
      obtain ⟨a, b, c, r1, r2, r3, -⟩ := x.kid hd hk
      have t1 : nw (tgE t) ≠ 3 ∧ (nw (tgE t) < 4 → False) ∧ (8 ≤ nw (tgE t) → nw (tgE t) < 12 → False) ∧ nw (tgE t) ≠ 13 ∧ nw (tgE t) ≠ 12 ∧ (nw (tgE t) = 7 ↔ tgE t = 7) := by rcases r2 with e | e | e | e <;> rw [e] <;> decide
      have dk := occF_kd (names := names) (r := r) hk
      refine big t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1 r1 fun s2 y y1 y2 y3 => wp_ite (fun q => absurd q t1.2.2.2.2.1) fun _ => ?_
      obtain ⟨a, b, c, -, -, -, i1, -, -, i4, -, i6, -⟩ := y.kid ((y1 0).den hd) hk
      refine wp_ev i1 (wp_seqS (sub y (by omega) i4 y3 fun s3 z z1 z2 z3 => wp_pure (wp_seqS ?_)))
      have xz := fun k => (y1 k).trans (z1 k) (Nat.le_refl _)
      obtain ⟨a', b', c', -, -, -, -, j2, -, j4, j5, -, j7, -⟩ := z.kid ((xz 0).den hd) hk
      refine (?_ : wp _ (fun o s' => o = .norm [obw (occF names r F || occF names r Y), 0, N ||| 5764607523034234880, nw (tgE t), N] ∧ ∃ u : Kx V G g0 s', (∀ k, x.Le k NoW u) ∧ u.top = x.top ∧ u.Oc names r) X s3).imp ?_ fun _ _ _ q => q
      · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨?_, z, xz, z2.trans y2, z3⟩
        · have q : occF names r F = false := obw0.1 q
          refine wp_ev j2 (sub z (by omega) j5 z3 fun s4 u u1 u2 u3 => wp_pure ⟨?_, u, fun k => (xz k).trans (u1 k) (Nat.le_refl _), (u2.trans z2).trans y2, u3⟩)
          rw [q, Bool.false_or]; rfl
        · have q : occF names r F = true := Bool.not_eq_false _ ▸ fun q' => q (obw0.2 q')
          rw [q, Bool.true_or]; rfl
      rintro _ s4 ⟨rfl, u, xu, top, u3⟩
      show wp (ite (obw (occF names r F || occF names r Y) = 0) _ _) _ _ _
      refine wp_ite (fun q => ?_) fun q => wp_pure ⟨?_, u, xu, top, u3⟩
      rotate_left
      · have q : (occF names r F || occF names r Y) = true := Bool.not_eq_false _ ▸ fun q' => q (obw0.2 q')
        rw [dk, q, Bool.true_or]
      have q : (occF names r F || occF names r Y) = false := obw0.1 q
      refine wp_ite (fun q2 => ?_) fun q2 => wp_pure ⟨?_, u, xu, top, u3⟩
      · obtain ⟨Z, hZ⟩ := Option.ne_none_iff_exists'.1 (r3.1 (t1.2.2.2.2.2.1 q2))
        obtain ⟨a', b', c', -, -, -, -, -, j3, -, -, -, -, j7⟩ := u.kid ((xu 0).den hd) hk
        obtain ⟨j7, j8⟩ := j7 Z hZ
        refine wp_ev j3 (sub u (by omega) j7 u3 fun s6 v v1 v2 v3 => wp_pure ⟨?_, v, fun k => (xu k).trans (v1 k) (Nat.le_refl _), v2.trans top, v3⟩)
        rw [dk, q, hZ, Bool.false_or]; rfl
      · have o0 : o = none := Classical.byContradiction fun x => q2 (t1.2.2.2.2.2.2 (r3.2 x))
        rw [dk, q, o0]; rfl
    | none =>
      obtain ⟨k, a, b, c, r', hk13, v⟩ := Den.view hd
      cases v with
      | app | lam | pi | letE => simp only [kdE, reduceCtorEq] at hk
      | proj e1 e2 o1 o2 o3 k1 =>
        rename_i S I E
        refine big (by decide) (by decide) (by decide) (by decide) r'.tg fun s2 y y1 y2 y3 => wp_ite (fun _ => ?_) fun q => absurd rfl q
        obtain ⟨a', b', -, -, l1, l2, -, l4, -, -, k2, l3⟩ := y.pkid ((y1 0).den hd) rfl
        refine wp_ev ((dm _ _ (by decide)).trans (congrArg some y3.md)) (wp_seqS ?_)
        have fin : ∀ (B : Bool) {s3 : St σ} (z : Kx V G g0 s3), (∀ k, x.Le k NoW z) → z.top = x.top → z.Oc names r → B = (r.isNone && names.contains (x.Q.fs.atoms.name S)) →
            wp (if ([obw B, 0, N ||| 5764607523034234880, 12, N] : List W).getD 0 0 = 0 then PM.ev (fun s => ld32 C s.mem (([obw B, 0, N ||| 5764607523034234880, 12, N] : List W).getD 4 0 <<< (4 : Nat) + 4)) fun y => (Fd C Nm.prog (nm [120, 111, 95, 111, 99, 99, 95, 103, 111]) [y]).call (fun w => PM.pure (SR.norm (([obw B, 0, N ||| 5764607523034234880, 12, N] : List W).set 0 w))) PM.throw
              else PM.pure (SR.norm [obw B, 0, N ||| 5764607523034234880, 12, N])) (fun o s3 => o = .norm [obw (occF names r (.proj (x.Q.fs.atoms.name S) I E)), 0, N ||| 5764607523034234880, 12, N] ∧ ∃ z : Kx V G g0 s3, (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ z.Oc names r) X s3 := fun B s3 z z1 z2 z3 hB => by
          obtain ⟨-, b', -, -, -, l2, -, -, -, -, k2, l3⟩ := z.pkid ((z1 0).den hd) rfl
          refine wp_ite (fun q => ?_) fun q => wp_pure ⟨?_, z, z1, z2, z3⟩
          · have q : B = false := obw0.1 q
            refine wp_ev l2 (sub z (by omega) k2 z3 fun s4 u u1 u2 u3 => wp_pure ⟨?_, u, fun k => (z1 k).trans (u1 k) (Nat.le_refl _), u2.trans z2, u3⟩)
            rw [occF, ← hB, q, Bool.false_or]; rfl
          · have q : B = true := Bool.not_eq_false _ ▸ fun q' => q (obw0.2 q')
            rw [occF, ← hB, q, Bool.true_or]
        cases r with
        | none =>
          refine wp_ite (fun _ => wp_ev l1 (wp_call (((y3.still (y := y.dec) y.le_dec rfl).occName ((y.le_dec (k := 0) (Z := NoW)).nm l4)).imp (fun w s3 ⟨hw, m1, m2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))) fun q => absurd rfl q
          subst hw
          have yz : ∀ k, y.Le k NoW (y.still (s' := s3) m1 m2) := fun k => y.le_still m1 m2
          exact fin _ (y.still m1 m2) (fun k => (y1 k).trans (yz k) (Nat.le_refl _)) y2 (y3.still (yz _) m1) (by rfl)
        | some r => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (fin false y y1 y2 y3 rfl)
      | bvar | sort => exact wp_ev r'.tg (wp_ite (fun q => absurd (show _ = (3 : W) from q) (by decide)) fun _ => wp_ite (fun _ => wp_pure (leaf rfl)) fun q => absurd (by decide) q)
      | const e1 e2 o1 o2 o3 =>
        refine wp_ev r'.tg (wp_ite (fun _ => wp_ev r'.a (wp_retS (wp_call (((hM.still (y := x.dec) x.le_dec rfl).occName (n := x.Q.fs.atoms.name _) ⟨_, e1, o1, rfl⟩).imp (fun w s3 ⟨hw, m1, m2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))) fun q => absurd rfl q)
        exact ⟨hw, x.still m1 m2, fun k => x.le_still m1 m2, rfl, hM.still (x.le_still m1 m2) m1⟩
      | fvar e1 o1 o2 k1 =>
        rename_i i T
        refine wp_ev r'.tg (wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure (wp_ite (fun _ => ?_) fun q => absurd rfl q)) fun q => absurd (by decide) q)))
        refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hM.md)) ?_
        cases r with
        | none =>
          refine wp_ite (fun _ => ?_) fun q => absurd rfl q
          refine wp_ev r'.b (sub x (by omega) k1 hM fun s3 z z1 z2 z3 => wp_pure ⟨?_, z, z1, z2, z3⟩)
          rw [occF]
        | some r =>
          obtain ⟨lo, hi⟩ := r
          obtain ⟨⟨g1, g0, g2⟩, g3⟩ := hM.rg lo hi rfl
          obtain ⟨g4, g5⟩ := lohi g1 g2
          have no : ¬ (lo ≤ i ∧ i < hi) → x.OcP names (some (lo, hi)) (.fvar i T) 0 s := fun q => leaf (by rw [occF]; exact decide_eq_false q)
          have rg : (nw i - nw lo < nw (hi - lo)) ↔ (lo ≤ i ∧ i < hi) := by
            rw [BitVec.lt_def, BitVec.toNat_sub, nw_toNat (n := i) (by omega), nw_toNat g1, nw_toNat g2]; omega
          refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_ev ((dm _ _ (by decide)).trans (congrArg some g3)) (wp_ev (r'.a.trans (congrArg some e1)) ?_)
          rw [g4, g5]
          refine wp_ite (fun q => wp_pure ⟨?_, x, fun _ => .refl _, rfl, hM⟩) fun q => wp_pure (no fun a => q (rg.2 a))
          rw [occF, decide_eq_true (rg.1 q)]; rfl
      | lit e1 e2 j1 j2 =>
        have e : (nw k : W).toNat = k := nw_toNat (by omega)
        have c3 : (3 : W).toNat = 3 := rfl
        have c4 : (4 : W).toNat = 4 := rfl
        have c8 : (8 : W).toNat = 8 := rfl
        have c12 : (12 : W).toNat = 12 := rfl
        exact wp_ev r'.tg (wp_ite (fun q => by have := congrArg BitVec.toNat q; omega) fun _ => wp_ite (fun q => by have := BitVec.lt_def.1 q; omega) fun _ => wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure (leaf rfl)) fun q => absurd (BitVec.lt_def.2 (by omega)) q)
          fun q => absurd (BitVec.le_def.2 (by omega)) q)))

set_option maxRecDepth 20000 in
/-- **`xo_mentions`** is `mentionsAnyConst`. -/
theorem Kx.mentions (x : Kx V G g0 s) {names : List Name} {N p : W} {t : Expr} (hd : x.D N t) (hp : x.Nma p names) :
    wp (Fd C Nm.prog (nm [120, 111, 95, 109, 101, 110, 116, 105, 111, 110, 115]) [N, p, nw names.length]) (fun w s' => w = obw (t.mentionsAnyConst names) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  unfold Fd
  rw [Nm.F_xo_mentions G.hctx]
  show wp (Nm.l_xo_mentions C N p (nw names.length)) _ _ _
  dsimp only [Nm.l_xo_mentions, Nm.s_xo_mentions]
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  obtain ⟨e1, z1, a1, b1, c1⟩ := y.par 68719478288 p (by decide) (by decide) (by decide) y3
  obtain ⟨e2, z2, a2, b2, c2⟩ := z1.par 68719478296 (nw names.length) (by decide) (by decide) (by decide) c1
  obtain ⟨e3, z3, a3, b3, c3⟩ := z2.par 68719478312 0 (by decide) (by decide) (by decide) c2
  have xz : ∀ k, x.Le k NoW z3 := fun k => ((((x.le_dec.trans (y1 k) (Nat.le_refl _)).trans (a1 k) (Nat.le_refl _))).trans (a2 k) (Nat.le_refl _)).trans (a3 k) (Nat.le_refl _)
  refine wp_upd e1 (wp_upd e2 (wp_upd e3 ?_))
  have oc : z3.Oc names none := by
    refine ⟨⟨p, ?_, ?_, (xz x.top).nm0 (.inr hp) (Nat.le_refl _)⟩, upd1_self (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) (68719478312 : W) 0, fun lo hi e => (nomatch e), _, c3, fun K hK => absurd rfl hK⟩
    · show (upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) 68719478312 0) 68719478288 = p; simp [upd1]
    · show (upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) 68719478312 0) 68719478296 = nw names.length; simp [upd1]
  refine wp_call ((occGo_wp _ z3.dec rfl ((z3.le_dec (k := 0) (Z := NoW)).den ((xz 0).den hd)) (oc.still z3.le_dec rfl)).imp (fun w s4 ⟨h1, u, u1, u2, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  exact ⟨by rw [h1, occF_none], u, fun k => ((xz k).trans z3.le_dec (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _), u2.trans (b3.trans (b2.trans (b1.trans y2)))⟩

set_option maxRecDepth 20000 in
/-- **`xo_nest_occ`** is `nestOcc`. -/
theorem Kx.nestOccW (x : Kx V G g0 s) {names : List Name} {N p : W} {t : Expr} {lo hi : Nat} (h1 : lo < 2 ^ 32) (h0 : lo ≤ hi) (h2 : hi - lo < 2 ^ 32) (hd : x.D N t) (hp : x.Nm0 p names) :
    wp (Nm.l_xo_nest_occ C N p (nw names.length) (nw lo) (nw hi)) (fun w s' => w = obw (t.nestOcc names lo hi) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  dsimp only [Nm.l_xo_nest_occ, Nm.s_xo_nest_occ]
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have ehl : nw hi - nw lo = nw (hi - lo) := nwS h0
  obtain ⟨e1, z1, a1, b1, c1⟩ := y.par 68719478288 p (by decide) (by decide) (by decide) y3
  obtain ⟨e2, z2, a2, b2, c2⟩ := z1.par 68719478296 (nw names.length) (by decide) (by decide) (by decide) c1
  obtain ⟨e3, z3, a3, b3, c3⟩ := z2.par 68719478304 (nw lo ||| (nw hi - nw lo) <<< (32 : Nat)) (by decide) (by decide) (by decide) c2
  obtain ⟨e4, z4, a4, b4, c4⟩ := z3.par 68719478312 1 (by decide) (by decide) (by decide) c3
  have xz : ∀ k, x.Le k NoW z4 := fun k => ((((x.le_dec.trans (y1 k) (Nat.le_refl _)).trans (a1 k) (Nat.le_refl _)).trans (a2 k) (Nat.le_refl _)).trans (a3 k) (Nat.le_refl _)).trans (a4 k) (Nat.le_refl _)
  refine wp_upd e1 (wp_upd e2 (wp_upd e3 (wp_upd e4 ?_)))
  have oc : z4.Oc names (some (lo, hi)) := by
    refine ⟨⟨p, ?_, ?_, (xz x.top).nm0 hp (Nat.le_refl _)⟩, upd1_self (upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) 68719478304 (nw lo ||| (nw hi - nw lo) <<< (32 : Nat))) (68719478312 : W) 1, fun lo' hi' e => ?_, _, c4, fun K hK => absurd rfl hK⟩
    · show (upd1 (upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) 68719478304 (nw lo ||| (nw hi - nw lo) <<< (32 : Nat))) 68719478312 1) 68719478288 = p; simp [upd1]
    · show (upd1 (upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) 68719478304 (nw lo ||| (nw hi - nw lo) <<< (32 : Nat))) 68719478312 1) 68719478296 = nw names.length; simp [upd1]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨⟨h1, h0, h2⟩, by show (upd1 (upd1 (upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw names.length)) 68719478304 (nw lo ||| (nw hi - nw lo) <<< (32 : Nat))) 68719478312 1) 68719478304 = _; rw [← ehl]; simp [upd1]⟩
  refine wp_call ((occGo_wp _ z4.dec rfl ((z4.le_dec (k := 0) (Z := NoW)).den ((xz 0).den hd)) (oc.still z4.le_dec rfl)).imp (fun w s4 ⟨h1, u, u1, u2, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  exact ⟨by rw [h1, occF_some], u, fun k => ((xz k).trans z4.le_dec (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _), u2.trans (b4.trans (b3.trans (b2.trans (b1.trans y2))))⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Oc.occName
#print axioms ConPanqueque.Lift.Front.occGo_wp
#print axioms ConPanqueque.Lift.Front.Kx.mentions
#print axioms ConPanqueque.Lift.Front.Kx.nestOccW
