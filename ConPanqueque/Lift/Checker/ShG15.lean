import ConPanqueque.Lift.Checker.ShG14

/-!
# the group: may a rule fire?

`sc_certs`: the constructor application in front of a recursor is compared with what the rule wants, and checked; or the
family of the constructor is never a proposition, and nothing is to be checked.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## Terms and levels -/

theorem subst_mk1 (u : Level) {ps : List Name} {us : List Level} (h : us.length = ps.length) : Level.subst (NM.Inst.mk' ps us).ps (NM.Inst.mk' ps us).us u = Level.subst ps us u := by
  cases ps with
  | nil => obtain rfl : us = [] := List.length_eq_zero_iff.mp h; rfl
  | cons => rfl

theorem never_ok {cvT : ConstantVal} {us : List Level} {u : Level} (hr : formerResSort cvT.type = some u) (h : (u.subst cvT.levelParams us).isNeverZero = true) : formerNeverZero cvT us = true := by
  unfold formerNeverZero formerZ
  rw [hr]; dsimp only
  rw [← Level.zeronessOf_subst, isNever_zeronessOf]; exact h

/-- One value behind the others. -/
theorem ins_last {v w : Nat → Expr} {m : Nat} {a : Expr} (ha : a.looseBVarsBounded 0 = true) (h1 : ∀ j, j < m → w j = v j) (h2 : w m = a) : ∀ (e : Expr) (k : Nat), ins v m (e.instantiate1 a (k + m)) k = ins w (m + 1) e k := by
  intro e
  induction e with
  | bvar i =>
    intro k
    simp only [ins, Expr.instantiate1]
    by_cases c1 : i = k + m
    · subst c1
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), show k + m - k = m by omega, h2]
      exact ins_self (bd0 ha k)
    · rw [ite_eq_right c1]
      by_cases c2 : k + m < i
      · rw [ite_eq_left c2]; simp only [ins]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show i - 1 - m = i - (m + 1) by omega]
      · rw [ite_eq_right c2]; simp only [ins]
        by_cases c3 : i < k
        · rw [ite_eq_left c3, ite_eq_left c3]
        · rw [ite_eq_right c3, ite_eq_right c3, ite_eq_left (by omega), ite_eq_left (by omega), h1 _ (by omega)]
  | fvar | sort | const | lit => intro k; rfl
  | app f a i1 i2 => intro k; simp only [ins, Expr.instantiate1, i1, i2]
  | lam t b i1 i2 | forallE t b i1 i2 => intro k; simp only [ins, Expr.instantiate1, i1, show k + m + 1 = k + 1 + m by omega, i2]
  | letE t x b i1 i2 i3 => intro k; simp only [ins, Expr.instantiate1, i1, i2, show k + m + 1 = k + 1 + m by omega, i3]
  | proj s i e i1 => intro k; simp only [ins, Expr.instantiate1, i1]

/-- **The values one after the other**, from the outside. -/
theorem instSpine_ins : ∀ {as : List Expr} (_ : ∀ a ∈ as, NM.rng a = 0) (e : Expr), Expr.instSpine as (as.length - 1) e = ins (argV as as.length) as.length e 0
  | [], _, e => (ins_zero e 0).symm
  | a :: as, h, e => by
    unfold Expr.instSpine
    rw [show (a :: as).length - 1 = as.length from rfl, instSpine_ins (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have := ins_last (v := argV as as.length) (w := argV (a :: as) (as.length + 1)) (m := as.length) (a := a) (bounded_of_rng (by decide) (Nat.le_of_eq (h a (List.mem_cons_self ..)))) (fun j hj => ?_) ?_ e 0
    · rw [Nat.zero_add] at this; exact this
    · unfold argV
      rw [show as.length + 1 - 1 - j = (as.length - 1 - j) + 1 by omega]; rfl
    · unfold argV
      rw [show as.length + 1 - 1 - as.length = 0 by omega]; rfl

theorem argV_take {As Ms : List Expr} {n : Nat} (hn : n ≤ As.length) : ∀ j, j < n → argV (As.take n) (As.take n).length j = argV (As ++ Ms) n j := fun j hj => by
  unfold argV
  rw [List.length_take, Nat.min_eq_left hn, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), List.getElem?_append_left (by omega)]

theorem mask8l {y : Nat} (h : y < 2 ^ 32) : (nw y &&& 4294967288 : W) = nw (y / 8 * 8) := by
  apply nw_eq
  rw [BitVec.toNat_and, nw64 (by omega), show (4294967288 : W).toNat = (2 ^ 29 - 1) <<< 3 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show y / 8 * 8 = (y >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h3 : 3 ≤ i
  · rw [show 3 + (i - 3) = i by omega]
    by_cases h4 : i - 3 < 29
    · simp [h3, h4]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  · simp [h3]

/-! ## The row of a rule -/

/-- The word for the kind of a rule. -/
def fireN : RecRuleFire → Nat | .plain => 0 | .nested _ _ => 1 | .levels _ => 2

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

theorem RlR.fn {m : W → W} {g : Gs} {r rP : Nat} {rl : RecRule} (h : RlR p m g r rP rl) : ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 12) = some (nw (fireN rl.fire)) := by
  obtain ⟨f, ls, o, h1, -, -, -, h2⟩ := h.fire
  revert h2; cases hf : rl.fire with
  | plain => intro h2; obtain rfl : f = 0 := h2; exact h1
  | nested lvls pins => intro h2; obtain rfl : f = 1 := h2.1; exact h1
  | levels lvls => intro h2; obtain rfl : f = 2 := h2.1; exact h1

/-- The levels that the constructor should have, where the rule has them. -/
theorem RlR.lv {m : W → W} {g : Gs} {r rP : Nat} {rl : RecRule} (h : RlR p m g r rP rl) (hn : rl.fire ≠ .plain) (cnP : Nat) (lps : List Name) (us : List Level) (ks : List Name) (As : List Expr) :
    ∃ ls, ld32 p.C m (104152956928 + nw r <<< (5 : Nat) + 16) = some (nw ls) ∧ ls < g.A.nls ∧ (recFireComparands rl cnP lps us ks As rP).1 = (g.A.lvls ls).map (Level.subst lps us) := by
  obtain ⟨f, ls, o, -, -, h1, -, h2⟩ := h.fire
  unfold recFireComparands
  revert h2 hn; cases hf : rl.fire with
  | plain => intro hn; exact absurd rfl hn
  | nested lvls pins => intro _ h2; exact ⟨ls, h1, h2.2.1, by rw [h2.2.2.1]⟩
  | levels lvls => intro _ h2; exact ⟨ls, h1, h2.2.1, by rw [h2.2.2]⟩

/-- The arguments, whatever the top of the stack is. -/
theorem hargs_up (K : Kx p φ X) (hG : Cg R op t) {g0 gc : Gs} {mc : W → W} {s0 s : St σ} {g : Gs} (h0 : At p R φ N s0 g0) {t' b : Nat} (hA : At p (Nst s0.mem g0 t' [] mc gc) φ N s g) {as : List Expr} (H : ∀ m g', R m g' → Args m g'.D b as) : Args s.mem g.D b as := by
  have h := H _ _ (Nst.out K.hY.fr K.hY.dm hG h0 hA).1.r
  refine h.cp fun k h1 h2 => ?_
  have := h.2.1; have := h.2.2.1
  exact (upd1_ne _ _ (nw_ne (by omega) (by decide) (by omega))).symm

/-- The second part of an array. -/
theorem Args.right {m : W → W} {D : Nat → Option Expr} {b : Nat} {as bs : List Expr} (h : Args m D b (as ++ bs)) {k : Nat} (hk : k ≤ bs.length) : Arb m D (b + 4 * as.length) k (argV bs k) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [List.length_append] at h3
  refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have := h4 (as.length + (k - 1 - j)) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rwa [show b + 4 * as.length + 4 * (k - 1 - j) = b + 4 * (as.length + (k - 1 - j)) by omega]

theorem Args.ldr {C : Ctx} (hC : Dm C) {m : W → W} {D : Nat → Option Expr} {b : Nat} {as bs : List Expr} (h : Args m D b (as ++ bs)) {j : Nat} {a : Expr} (hj : bs[j]? = some a) :
    ∃ r, ld32 C m (nw (b + 4 * as.length) + nw j <<< (2 : Nat)) = some (nw r) ∧ D r = some a := by
  have hl : j < bs.length := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨r, h1, h2⟩ := h.ld hC (j := as.length + j) (a := a) (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj)
  have h3 := h.2.2.1
  rw [List.length_append] at h3
  refine ⟨r, ?_, h2⟩
  rw [nw_shl (by omega), nw_add] at h1 ⊢
  rw [← h1]; congr 2; omega

theorem tele_ins {Ms : List Expr} {k : Nat} {a : Expr} (hg : Ms[k]? = some a) (hv : ∀ x ∈ Ms, NM.rng x = 0) (C : Expr) : ins (argV Ms (k + 1)) (k + 1) C 0 = (ins (argV Ms k) k C 1).instantiate1 a := by
  rw [argV_succ _ hg]
  refine (ins_cons (fun j hj => ?_) C 0).symm
  have hl : k < Ms.length := (List.getElem?_eq_some_iff.1 hg).1
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact bounded_of_rng (by decide) (Nat.le_of_eq (hv _ (List.getElem_mem _)))

theorem drop_get {Ms : List Expr} {k : Nat} {a : Expr} (hg : Ms[k]? = some a) : Ms.drop k = a :: Ms.drop (k + 1) := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  exact List.drop_eq_getElem_cons hl

theorem argV_mem {as : List Expr} {k : Nat} (hk : k ≤ as.length) : ∀ j, j < k → argV as k j ∈ as := fun j hj => by
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

set_option maxHeartbeats 3200000 in
/-- **`sc_certs`.** -/
theorem step_certs (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (r i rec cj us mj b : Nat) (As Ms : List Expr) (cv cvj : ConstantVal) (mI rP cnP cnF : Nat) (isK : Bool) (T : Name) (rules : List RecRule) (rl : RecRule) (ur : List Level)
    (hA : At p R φ N s g) (hr : rec < 2 ^ 27) (hf : p.env.find? (g.A.name rec) = some (.recInfo cv mI rP isK rules)) (hm : rl ∈ rules) (hrl : ∀ m g', Inv p m g' → g'.A.name = g.A.name → RlR p m g' r rP rl) (hj : cj < 2 ^ 27)
    (hct : p.env.find? (g.A.name cj) = some (.ctorInfo cvj cnP cnF T)) (hus : us < g.A.nls) (hi' : i < g.A.nin) (hI : g.A.inst i = NM.Inst.mk' cv.levelParams ur) (hur : ur.length = cv.levelParams.length)
    (lA : As.length = mI) (lM : Ms.length = cnP + rl.nfields) (hargs : ∀ m g', R m g' → Args m g'.D b (As ++ Ms)) (hSb : ∀ a ∈ As ++ Ms, Sb op a) :
    wp (Nm.l_sc_certs p.C (nw r) (nw i) (nw rec) (nw cj) (nw us) (nw mj) (nw b) (nw (b + 4 * mI)) (nw cnP)) (Bo p R φ N g (CertP p.env isK T cvj cnP cv ur (g.A.lvls us) rl rP mI As Ms)) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hcR := hG.cl.cla.clo
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨Rl, row⟩ := K.hT.row
  refine wp_ev (hrl _ _ hA.inv rfl).fn (wp_retS ?_)
  generalize hL : [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] = L at *
  -- the levels that the rule wants
  refine wp_sr (fun vs s' => ∃ cmp g1, vs = nw cmp :: L ∧ At p R φ N s' g1 ∧ Up g g1 ∧ cmp < g1.A.nls ∧ g1.A.lvls cmp = (recFireComparands rl cnP cv.levelParams ur cvj.levelParams As rP).1) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hp : rl.fire = .plain := by
        cases hf : rl.fire with
        | plain => rfl
        | nested => rw [hf] at q; exact absurd q (show ¬ nw 1 = 0 by decide)
        | levels => rw [hf] at q; exact absurd q (show ¬ nw 2 = 0 by decide)
      obtain ⟨w, hw⟩ := row _ _ hA.inv cj hj
      obtain ⟨cl, _, _, _, g1, g2, -⟩ := hw.gen _ hct
      obtain ⟨o, o1, o2, o3, o4⟩ := K.hT.ln _ _ hA.inv _ _ g2
      refine wp_ev (ld_top K hG hA.r) (wp_ev hw.ix (wp_ev g1 (wp_ev o2 (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_))))
      have g2 : Lvl.NmL p.C s.mem g.A cl cvj.levelParams := g2
      have o2 : ld32 p.C s.mem (91268055040 + nw cl <<< (4 : Nat) + 4) = some (nw cvj.levelParams.length) := o2
      have o3 : o + cvj.levelParams.length < 2 ^ 28 := o3
      obtain ⟨Ql, hQl⟩ := K.hT.lp
      obtain ⟨e1, e2⟩ := hQl _ _ hA.inv cj w _ _ hj hct hw
      have cl32 : cl < 2 ^ 32 := by have := g2.1; have := (K.hS.ok _ _ hA.inv).2.2.1; omega
      obtain rfl : cl = Ql cj := (nw_iff (by omega) (by omega)).1 (Option.some.inj (g1.symm.trans e1))
      dsimp only [ConstantInfo.toConstantVal] at q ⊢
      generalize hn : cvj.levelParams.length = n at *
      have q : ¬ (148176367616 : W) < nw t + nw n <<< (2 : Nat) + 64 := q
      rw [nw_shl (by omega), nw_add, show (64 : W) = nw 64 from rfl, nw_add, show (148176367616 : W) = nw 148176367616 from rfl, nw_lt (by omega) (by omega)] at q
      show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t + ((nw n + 2) <<< (2 : Nat) &&& 4294967288))) _) _ _ _
      rw [show (nw n + 2 : W) = nw (n + 2) from nw_add n 2, nw_shl (by omega), mask8l (by omega), nw_add]
      generalize hT' : t + 2 ^ 2 * (n + 2) / 8 * 8 = T'
      refine ent_wp K hG hA (by omega) (by omega) fun s2 h2 _ => wp_popS ?_
      have hss := hG.ss _ _ hA.r
      have hlen : ∀ {l : List Nat} {j x : Nat}, l[j]? = some x → j < l.length := fun h => (List.getElem?_eq_some_iff.1 h).1
      refine wp_sr (fun vs s' => ∃ g' mc gc, ∃ l : List Nat, l.length = n ∧ vs = nw n :: nw n :: nw (Ql cj) :: nw t :: 0 :: L ∧ At p (Nst s.mem g T' [] mc gc) φ N s' g' ∧ Up g g' ∧ (∀ (j x : Nat), l[j]? = some x → rd mc (t + 4 * j) = x ∧ x < gc.A.nl) ∧
          l.map gc.A.lvl = cvj.levelParams.map fun p => Level.subst cv.levelParams ur (.param p)) (fun _ _ => False) (by exact fun _ _ h => h.elim)
        (wp_while (fun vs s' => ∃ k g' mc gc, ∃ l : List Nat, l.length = k ∧ k ≤ n ∧ vs = nw k :: nw n :: nw (Ql cj) :: nw t :: 0 :: L ∧ At p (Nst s.mem g T' [] mc gc) φ N s' g' ∧ Up g g' ∧ (∀ (j x : Nat), l[j]? = some x → rd mc (t + 4 * j) = x ∧ x < gc.A.nl) ∧
          l.map gc.A.lvl = (cvj.levelParams.take k).map fun p => Level.subst cv.levelParams ur (.param p)) ?_ ⟨0, g, s2.mem, g, [], rfl, Nat.zero_le _, by rw [← hL]; rfl, h2, Up.refl _, fun j x h => by simp at h, rfl⟩) ?_
      · rintro _ s3 ⟨k, g3, mc, gc, l, lk, k1, rfl, h3, u3, l1, l2⟩
        refine ⟨if nw k < nw n then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
        · have : ¬ nw k < nw n := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
          rw [nw_lt (by omega) (by omega)] at this
          obtain rfl : k = n := by omega
          exact ⟨g3, mc, gc, l, lk, rfl, h3, u3, l1, by rw [l2, ← hn, List.take_length]⟩
        have hk : k < n := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
        have h3 := h3.dec
        revert h3; generalize s3.dec = s3; intro h3
        have hct3 : p.env.find? (g3.A.name cj) = some (.ctorInfo cvj cnP cnF T) := by rw [u3.A.name]; exact hct
        obtain ⟨w', hw'⟩ := row _ _ h3.inv cj hj
        obtain ⟨cl', _, _, _, g1', g2', -⟩ := hw'.gen _ hct3
        have g2' : Lvl.NmL p.C s3.mem g3.A cl' cvj.levelParams := g2'
        obtain ⟨e1', e2'⟩ := hQl _ _ h3.inv cj w' _ _ hj hct3 hw'
        have cl32' : cl' < 2 ^ 32 := by have := g2'.1; have := (K.hS.ok _ _ h3.inv).2.2.1; omega
        obtain rfl : cl' = Ql cj := (nw_iff (by omega) (by omega)).1 (Option.some.inj (g1'.symm.trans e1'))
        obtain ⟨o', o1', -, o3', o4'⟩ := K.hT.ln _ _ h3.inv _ _ g2'
        have hget : cvj.levelParams[k]? = some (cvj.levelParams[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
        generalize cvj.levelParams[k]'(by omega) = x at hget
        obtain ⟨y, y1, y2, y3⟩ := o4' k x hget
        refine wp_ev o1' (wp_ev y3 ?_)
        have ccl := (Nst.clp (m0 := s.mem) (g0 := g) (t := T') (vs := []) (mc := mc) (gc := gc)).cla.clo
        refine wp_nx ccl h3 (K.hS.lv X _ g3 4 y 0 (.param (g3.A.name y)) K.hY h3.dec.inv (K.hφ.same h3.dec.ffi) (.inr (.inr (.inr ⟨rfl, rfl, y1, rfl⟩)))) ?_
        rintro _ s4 g4 h4 u4 ⟨j, rfl, j1, j2⟩
        refine wp_popS ?_
        subst hL
        have hi4 : i < g4.A.nin := Nat.lt_of_lt_of_le hi' (u3.trans u4).A.nin
        refine wp_nx ccl h4 (K.hS.li X _ g4 j i K.hY h4.dec.inv (K.hφ.same h4.dec.ffi) j1 hi4) ?_
        rintro _ s5 g5 h5 u5 ⟨z, rfl, z1, z2⟩
        have z28 := (K.hS.ok _ _ h5.inv).2.1
        have uc : gc.A.Ext g5.A := h5.r.up.A
        refine put_wp K (by rw [hss]; omega) h5 (a := t + 4 * k) (by omega) (by rw [hss]; omega) (by omega) (by omega) (by omega) (by omega) (by show (nw t + nw k <<< (2 : Nat) : W) = _; rw [nw_shl (by omega)]; exact nw_add _ _) fun s6 h6 w1 w2 => wp_pure ?_
        refine ⟨k + 1, g5, s6.mem, g5, l ++ [z], by rw [List.length_append, lk]; rfl, hk, ?_, h6, u3.trans (u4.trans u5), fun j' x' hx => ?_, ?_⟩
        · show (nw k + 1) :: _ = _
          rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
        · by_cases c : j' < k
          · rw [List.getElem?_append_left (by omega)] at hx
            obtain ⟨b1, b2⟩ := l1 j' x' hx
            exact ⟨(w2 _ (by omega) (by omega) (by omega) (by omega)).trans b1, Nat.lt_of_lt_of_le b2 uc.nl⟩
          · have := hlen hx
            rw [List.length_append, lk] at this
            obtain rfl : j' = k := by have : j' < k + 1 := this; omega
            rw [List.getElem?_append_right (by omega), lk, Nat.sub_self] at hx
            obtain rfl : z = x' := Option.some.inj hx
            exact ⟨w1, z1⟩
        · rw [List.map_append, List.take_add_one, hget, List.map_append, ← l2]
          refine congr (congrArg _ (List.map_congr_left fun q hq => ?_)) ?_
          · obtain ⟨j', hj'⟩ := List.getElem?_of_mem hq
            exact uc.lvl _ (l1 j' q hj').2
          · show [g5.A.lvl z] = [Level.subst cv.levelParams ur (.param x)]
            rw [z2, j2, (u3.trans u4).A.inst _ hi', hI, subst_mk1 _ hur, y2]
      rintro _ s3 ⟨g3, mc, gc, l, lk, rfl, h3, u3, l1, l2⟩
      have ccl := (Nst.clp (m0 := s.mem) (g0 := g) (t := T') (vs := []) (mc := mc) (gc := gc)).cla.clo
      refine wp_sr (fun vs s' => ∃ z g', vs = nw n :: nw n :: nw (Ql cj) :: nw t :: nw z :: L ∧ At p (Nst s.mem g T' [] mc gc) φ N s' g' ∧ z < g'.A.nls ∧ g'.A.lvls z = cvj.levelParams.map fun p => Level.subst cv.levelParams ur (.param p)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
      · have hll := K.hS.ll X s3.dec g3 t l K.hY h3.dec.inv (K.hφ.same h3.dec.ffi) (by omega) (by omega) (by omega) (by omega) fun j x hx => by
          obtain ⟨b1, b2⟩ := l1 j x hx
          have := hlen hx
          exact ⟨(rd_congr (by omega) (h3.r.ct _ (by omega) (by omega) (by omega))).trans b1, Nat.lt_of_lt_of_le b2 h3.r.up.A.nl⟩
        rw [lk] at hll
        refine wp_nx ccl h3 hll ?_
        rintro _ s4 g4 h4 u4 ⟨z, rfl, z1, z2⟩
        refine wp_pure ⟨z, g4, rfl, h4, z1, ?_⟩
        rw [z2, ← l2]
        refine List.map_congr_left fun q hq => ?_
        obtain ⟨j', hj'⟩ := List.getElem?_of_mem hq
        exact h3.r.up.A.lvl _ (l1 j' q hj').2
      rintro _ s4 ⟨z, g4, rfl, h4, z1, z2⟩
      refine out_wp K hG hA h4 fun s5 h5 u5 => wp_pure ⟨z, g4, rfl, h5, u5, z1, ?_⟩
      rw [z2]; unfold recFireComparands; rw [hp]
    · obtain ⟨ls, l1, l2, l3⟩ := (hrl _ _ hA.inv rfl).lv (fun c => q (by rw [c]; rfl)) cnP cv.levelParams ur cvj.levelParams As
      refine wp_ev l1 (wp_callN hA.clk (fun _ => sc_ls_wp K.ctx K.hY K.hS hG.clu K.hφ hA.dec l2 hi') ?_)
      rintro _ s1 hc ⟨g1, r1, rfl, h1, u1, r2, r3⟩
      refine wp_pure ⟨r1, g1, by rw [← hL], h1, u1, r2, ?_⟩
      rw [r3, l3, hI]
      exact List.map_congr_left fun x _ => subst_mk1 x hur
  rintro _ s1 ⟨cmp, g1, rfl, h1, u1, cl, cv1⟩
  subst hL
  have hrc : mI < 2 ^ 32 ∧ rP ≤ mI ∧ ∀ {m : W → W} {g' : Gs}, Inv p m g' → g'.A.name = g.A.name → ∃ w, ld32 p.C m (98784247808 + nw rec <<< (2 : Nat)) = some (nw w) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 48) = some (nw mI) ∧ ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + 52) = some (nw rP) := by
    obtain ⟨w, hw⟩ := row _ _ hA.inv rec hr
    obtain ⟨a1, a2, -⟩ := hw.recu _ _ _ _ _ hf
    refine ⟨a1, a2, fun hi hn => ?_⟩
    obtain ⟨w, hw⟩ := row _ _ hi rec hr
    obtain ⟨-, -, a3, a4, -⟩ := hw.recu _ _ _ _ _ (by rw [hn]; exact hf)
    exact ⟨w, hw.ix, a3, a4⟩
  obtain ⟨mI32, rPm, hrc⟩ := hrc
  have sMs : ∀ a ∈ Ms, Sb op a := fun a h => hSb a (List.mem_append_right _ h)
  have sAs : ∀ a ∈ As, Sb op a := fun a h => hSb a (List.mem_append_left _ h)
  have hct1 : p.env.find? (g1.A.name cj) = some (.ctorInfo cvj cnP cnF T) := by rw [u1.A.name]; exact hct
  obtain ⟨w, hw⟩ := row _ _ h1.inv cj hj
  obtain ⟨cnP32, -, ind, -, -, c44, i27, iT⟩ := hw.ctor _ _ _ _ hct1
  obtain ⟨wi, hwi⟩ := row _ _ h1.inv ind i27
  -- never a proposition
  refine wp_ev hw.ix (wp_ev c44 (wp_ev hwi.ix (wp_ev hwi.kd (wp_sr (fun vs s' => ∃ g2, vs = nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g2 ∧ Up g1 g2) _ (by exact fun _ _ h => h) ?_ ?_))))
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨g1, rfl, h1, Up.refl _⟩
    obtain ⟨cvT, caps, hind⟩ := kind_ind ((kindW (by decide)).1 q)
    obtain ⟨q1, _, _, res, m1, m2, m3, -, -, -, -, -, m4, m5⟩ := hwi.gen _ hind
    obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h1.inv cmp cl
    have l28 : cvT.levelParams.length < 2 ^ 32 := by
      obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ h1.inv _ _ m2
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans ln (by decide))
    refine wp_ev hwi.ix (wp_ev m3 (wp_ev ll1 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨g1, rfl, h1, Up.refl _⟩)))
    have e1 : cvT.levelParams.length = (g1.A.lvls cmp).length := (nw_iff (by omega) (by omega)).1 q
    refine wp_ev hwi.ix (wp_ev m4 (wp_ite (fun q => ?_) fun _ => wp_pure ⟨g1, rfl, h1, Up.refl _⟩))
    refine wp_ev hwi.ix (wp_ev m1 (wp_popS (wp_nx hcR h1 (K.hS.im X _ g1 q1 cmp _ K.hY h1.dec.inv (K.hφ.same h1.dec.ffi) m2 cl) ?_)))
    rintro _ s2 g2 h2 u2 ⟨I, rfl, j1, j2⟩
    obtain ⟨wi', hwi'⟩ := row _ _ h2.inv ind i27
    obtain ⟨_, _, _, res', -, -, -, -, -, -, -, -, m4', m5'⟩ := hwi'.gen _ (by rw [u2.A.name]; exact hind)
    rcases m5' with ⟨-, c⟩ | ⟨r1, r2⟩
    · rcases m5 with ⟨rfl, -⟩ | ⟨-, c'⟩
      · exact absurd rfl q
      · exact nomatch c.symm.trans c'
    refine wp_ev hwi'.ix (wp_ev m4' (wp_popS (wp_nx hcR h2 (K.hS.li X _ g2 res' I K.hY h2.dec.inv (K.hφ.same h2.dec.ffi) r1 j1) ?_)))
    rintro _ s3 g3 h3 u3 ⟨j, rfl, k1, k2⟩
    refine wp_popS (wp_callN h3.clk (fun _ => K.hS.nz X s3.dec g3 j h3.dec.inv k1) ?_)
    rintro w' s4 n4 ⟨m1', f1', hw'⟩
    have h4 : At p R φ N s4 g3 := ⟨by rw [m1']; exact h3.inv, by rw [m1']; exact h3.r, by rw [f1']; exact h3.ffi, n4⟩
    refine wp_ite (fun _ => wp_pure ⟨g3, rfl, h4, u2.trans u3⟩) fun q => wp_pure ⟨g3, h4, u1.trans (u2.trans u3), fun _ => ⟨false, .bvar 0, ?_, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun h => nomatch h⟩⟩
    rw [← cv1]
    refine .inr (.inr ⟨cvT, caps, ?_, e1, never_ok r2 ?_⟩)
    · unfold ctorFamily; rw [← iT, hind]
    · dsimp only [ConstantInfo.toConstantVal] at j2
      rw [j2, subst_mk1 _ e1.symm] at k2
      rw [← k2]
      cases h : (g3.A.lvl j).isNeverZero with
      | true => rfl
      | false => exact absurd (hw'.2 h) q
  clear hw hwi c44
  rintro _ s2 ⟨g2, rfl, h2, u2⟩
  have u2 := u1.trans u2
  have cl2 : cmp < g2.A.nls ∧ g2.A.lvls cmp = (recFireComparands rl cnP cv.levelParams ur cvj.levelParams As rP).1 := ⟨Nat.lt_of_lt_of_le cl (by rename_i u; exact u.A.nls), by rename_i u; rw [u.A.lvls _ cl]; exact cv1⟩
  -- the levels
  refine wp_sr (fun vs s' => ∃ g3, vs = nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g3 ∧ Up g g3 ∧ Level.isEquivList (g.A.lvls us) (recFireComparands rl cnP cv.levelParams ur cvj.levelParams As rP).1 = true) _ (by exact fun _ _ h => h) ?_ ?_
  · refine wp_nx hcR h2 (K.hS.les X _ g2 us cmp K.hY h2.dec.inv (K.hφ.same h2.dec.ffi) (Nat.lt_of_lt_of_le hus u2.A.nls) cl2.1) fun ok s3 g3 h3 u3 e3 => ?_
    refine wp_ite (fun _ => wp_pure (Bo.no h3 (u2.trans u3))) fun q => wp_pure ⟨g3, rfl, h3, u2.trans u3, ?_⟩
    have := e3 q
    rwa [u2.A.lvls _ hus, cl2.2] at this
  clear cl2 h2 u2 cv1 cl hct1 h1 u1
  rintro _ s3 ⟨g3, rfl, h3, u3, lvq⟩
  have hrl3 := hrl _ _ h3.inv u3.A.name
  refine wp_ev hrl3.fn (wp_sr (fun vs s' => vs = nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g3 ∧ ((∃ lvls pins, rl.fire = .nested lvls pins ∧ pins.length = cnP) ∨ (∀ lvls pins, rl.fire ≠ .nested lvls pins) ∧ cnP ≤ mI)) _ (by exact fun _ _ h => h) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => ?_
    · obtain ⟨f, ls, o, -, -, -, -, h⟩ := hrl3.fire
      cases hf : rl.fire with
      | plain => rw [hf] at q; exact absurd q (show ¬ nw 0 = 1 by decide)
      | levels lvls => rw [hf] at q; exact absurd q (show ¬ nw 2 = 1 by decide)
      | nested lvls pins =>
        rw [hf] at h
        obtain ⟨-, -, -, h1, h2, -⟩ := h
        exact wp_ev h1 (wp_ite (fun _ => wp_pure (Bo.no h3 u3)) fun q => wp_pure ⟨rfl, h3, .inl ⟨lvls, pins, rfl, (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)⟩⟩)
    · obtain ⟨w, w1, w2, -⟩ := hrc h3.inv u3.A.name
      refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure (Bo.no h3 u3)) fun q' => wp_pure ⟨rfl, h3, .inr ⟨fun lvls pins c => q (by rw [c]; rfl), ?_⟩⟩))
      have := mt (nw_lt (by omega) (by omega)).2 q'
      omega
  clear hrl3 h3
  rintro _ s4 ⟨rfl, h4, hfire⟩
  have csl : (recFireComparands rl cnP cv.levelParams ur cvj.levelParams As rP).2.length = cnP := by
    unfold recFireComparands
    rcases hfire with ⟨lvls, pins, e, hl⟩ | ⟨ne, hl⟩
    · rw [e]; simp only [List.length_map]; exact hl
    · cases hf : rl.fire with
      | nested lvls pins => exact absurd hf (ne _ _)
      | plain | levels => simp only [List.length_take]; omega
  have cN : Ms.length < 2 ^ 32 := by
    have h1 := (hargs _ _ h4.r).2.1
    have h2 := (hargs _ _ h4.r).2.2.1
    rw [List.length_append] at h2; omega
  generalize hcs : (recFireComparands rl cnP cv.levelParams ur cvj.levelParams As rP).2 = cs at csl
  have dge : ∀ {m : W → W} {g' : Gs}, R m g' → Args m g'.D b (As ++ Ms) := fun h => hargs _ _ h
  have bl0 := (dge h4.r).2.1
  have bl := (dge h4.r).2.2.1
  rw [List.length_append] at bl
  -- the parameters
  refine wp_popS (wp_sr (fun vs s' => ∃ g5, vs = nw cnP :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g5 ∧ Up g g5 ∧ Der p.env (.cvl (Ms.take cnP) cs)) _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ k g5, vs = nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ k ≤ cnP ∧ At p R φ N s' g5 ∧ Up g g5 ∧ ∀ (j : Nat) (x y : Expr), j < k → Ms[j]? = some x → cs[j]? = some y → Der p.env (.cv x y)) ?_ ⟨0, g3, rfl, Nat.zero_le _, h4, u3, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) ?_)
  · clear h4
    rintro _ s5 ⟨k, g5, rfl, k1, h5, u5, hk⟩
    refine ⟨if nw k < nw cnP then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw k < nw cnP := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : k = cnP := by omega
      refine ⟨g5, rfl, h5, u5, cvl_of (by rw [List.length_take]; omega) fun j x y h1 h2 => ?_⟩
      rw [List.getElem?_take] at h1
      split at h1
      · exact hk j x y ‹_› h1 h2
      · exact nomatch h1
    have hi : k < cnP := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have h5 := h5.dec
    revert h5; generalize s5.dec = s5; intro h5
    have hl : k < (As ++ Ms).length := by rw [List.length_append]; omega
    obtain ⟨n0, p0, p0'⟩ := (dge h5.r).ld hC (List.getElem?_eq_getElem hl)
    have hrl5 := hrl _ _ h5.inv u5.A.name
    refine wp_ev p0 (wp_ev hrl5.fn (wp_popS (wp_sr (fun vs s' => ∃ y Y g6, vs = nw y :: nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g6 ∧ Up g5 g6 ∧ g6.D y = some Y ∧ cs[k]? = some Y ∧ Sb op Y) _ (by exact fun _ _ h => h) ?_ ?_)))
    · refine wp_ite (fun q => ?_) fun q => wp_pure ?_
      · obtain ⟨f, ls, o, -, -, -, po, h⟩ := hrl5.fire
        cases hf : rl.fire with
        | plain => rw [hf] at q; exact absurd q (show ¬ nw 0 = 1 by decide)
        | levels lvls => rw [hf] at q; exact absurd q (show ¬ nw 2 = 1 by decide)
        | nested lvls pins =>
          rw [hf] at h
          obtain ⟨-, -, -, h1, h2, h3⟩ := h
          have pl : pins.length = cnP := by
            rcases hfire with ⟨_, _, e, e'⟩ | ⟨ne, -⟩
            · rw [hf] at e; cases e; exact e'
            · exact absurd hf (ne _ _)
          obtain ⟨P, hP⟩ : ∃ P, pins[k]? = some P := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨n, n1, n2, n3, n4, n5⟩ := h3 k _ hP
          have hY : cs[k]? = some (Expr.instSpine (As.take rP) (rP - 1) (P.instantiateLevelParams cv.levelParams ur)) := by
            rw [← hcs]; unfold recFireComparands; rw [hf]
            show (pins.map _)[k]? = _
            rw [List.getElem?_map, hP]; rfl
          rw [← nw_add] at n1
          have i5 : i < g5.A.nin := Nat.lt_of_lt_of_le hi' u5.A.nin
          have hI5 : lf (g5.A.inst i) P = P.instantiateLevelParams cv.levelParams ur := by rw [u5.A.inst _ hi', hI]; exact NM.Inst.mk'_inst _ hur
          refine wp_ev po (wp_ev n1 (wp_sr (fun vs s' => ∃ y g6, vs = nw y :: nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g6 ∧ Up g5 g6 ∧ g6.D y = some (lf (g5.A.inst i) P)) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_))
          · exact cA h5 (sc_instlv_wp K.ctx K.hY K.hS hG.clt K.hφ h5.dec n3 n2 i5) fun s6 g6 r6 h6 u6 e6 => wp_pure ⟨r6, g6, rfl, h6, u6, e6⟩
          rintro _ s6 ⟨y, g6, rfl, h6, u6, e6⟩
          obtain ⟨v, v1, v2⟩ := h6.inv.rdG hC e6
          refine wp_ev v1 (wp_ite (fun _ => wp_throw (bad h6)) fun q => ?_)
          rw [v2] at q
          have rle := NM.rng_le (lf (g5.A.inst i) P)
          have r65 : NM.rng (lf (g5.A.inst i) P) < 65535 := Nat.lt_of_le_of_ne rle fun c => q (by rw [c]; rfl)
          have rn := rng_of_bd r65 (lf_bd (I := g5.A.inst i) n5)
          obtain ⟨w, w1, -, w2⟩ := hrc h6.inv (u5.trans u6).A.name
          have tl : (As.take rP).length = rP := by rw [List.length_take]; omega
          have hv : ∀ j, j < rP → argV (As ++ Ms) rP j ∈ As ++ Ms := argV_mem (by rw [List.length_append]; omega)
          refine wp_ev w1 (wp_ev w2 (cA h6 (sc_inst_wp K.ctx K.hY K.hS hG.cl.cla K.hφ h6.dec e6 ((dge h6.dec.r).arb (by rw [List.length_append]; omega)) r65 rn) fun s7 g7 r7 h7 u7 e7 => wp_pure ⟨r7, _, g7, rfl, h7, u6.trans u7, e7, ?_, ?_⟩))
          · rw [hY, hI5]
            have := instSpine_ins (as := As.take rP) (fun a h => (sAs a (List.mem_of_mem_take h)).1) (P.instantiateLevelParams cv.levelParams ur)
            rw [tl] at this
            rw [this]
            refine congrArg some (ins_congr (Nat.le_refl _) (fun j hj => ?_) (bounded_of_rng' (by rw [← hI5]; exact r65) (by rw [← hI5]; omega)))
            have := argV_take (As := As) (Ms := Ms) (n := rP) (by omega) j hj
            rwa [tl] at this
          · refine ⟨Nat.le_zero.1 (rng_ins (fun j hj => (hSb _ (hv j hj)).1) r65 (by omega)).2, fun l q => ?_⟩
            rcases leaves_ins _ 0 q with q | ⟨j, hj, q⟩
            · rw [lf_leaves n4] at q; exact nomatch q
            · exact (hSb _ (hv j hj)).2 l q
      · obtain ⟨ne, le⟩ : (∀ lvls pins, rl.fire ≠ .nested lvls pins) ∧ cnP ≤ mI := by
          rcases hfire with ⟨_, _, e, -⟩ | h
          · exact absurd (show nw (fireN rl.fire) = 1 by rw [e]; rfl) q
          · exact h
        have e : cs = As.take cnP := by
          rw [← hcs]; unfold recFireComparands
          cases hf : rl.fire with
          | nested lvls pins => exact absurd hf (ne _ _)
          | plain | levels => rfl
        refine ⟨n0, _, g5, rfl, h5, Up.refl _, p0', ?_, hSb _ (List.getElem_mem hl)⟩
        rw [e, List.getElem?_take, ite_eq_left hi, List.getElem_append_left (by omega), List.getElem?_eq_getElem]
    rintro _ s6 ⟨y, Y, g6, rfl, h6, u6, e6, c6, sY⟩
    have hg : Ms[k]? = some (Ms[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have sM := sMs _ (List.getElem_mem (show k < Ms.length by omega))
    generalize Ms[k]'(by omega) = A at hg sM
    obtain ⟨n1, p1, p1'⟩ := (dge h6.r).ldr hC hg
    rw [lA] at p1
    refine wp_ev p1 (cBo h6 (fun hc => (ih _ hc).eq R op t hG _ _ n1 y A Y h6.dc p1' e6 sM sY) fun ok s7 g7 h7 u7 e7 => wp_ite (fun _ => wp_pure (Bo.no h7 (u5.trans (u6.trans u7)))) fun qk => wp_pure ⟨k + 1, g7, ?_, hi, h7, u5.trans (u6.trans u7), fun j x y h1 h2 h3 => ?_⟩)
    · show (nw k + 1) :: _ = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    · by_cases e : j = k
      · subst e; cases hg.symm.trans h2; cases c6.symm.trans h3; exact e7 qk
      · exact hk j x y (by omega) h2 h3
  clear h4
  subst hcs
  rintro _ s5 ⟨g5, rfl, h5, u5, hcvl⟩
  -- the type of the constructor
  have hct5 : p.env.find? (g5.A.name cj) = some (.ctorInfo cvj cnP cnF T) := by rw [u5.A.name]; exact hct
  obtain ⟨w, hw⟩ := row _ _ h5.inv cj hj
  obtain ⟨q1, _, _, _, m1, m2, m3, -⟩ := hw.gen _ hct5
  have hus5 := Nat.lt_of_lt_of_le hus u5.A.nls
  obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h5.inv us hus5
  have l28 : cvj.levelParams.length < 2 ^ 32 := by
    obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ h5.inv _ _ m2
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans ln (by decide))
  refine wp_ev ll1 (wp_ev hw.ix (wp_ev m3 (wp_ite (fun _ => wp_pure (Bo.no h5 u5)) fun q => ?_)))
  have lvl : (g.A.lvls us).length = cvj.levelParams.length := by
    rw [← u5.A.lvls _ hus]; exact (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  refine wp_ev hw.ix (wp_ev m1 (wp_nx hcR h5 (K.hS.im X _ g5 q1 us _ K.hY h5.dec.inv (K.hφ.same h5.dec.ffi) m2 hus5) ?_))
  rintro _ s6 g6 h6 u6 ⟨I, rfl, j1, j2⟩
  rw [u5.A.lvls _ hus] at j2
  obtain ⟨w, hw⟩ := row _ _ h6.inv cj hj
  obtain ⟨_, ty, _, _, -, -, -, m4, ⟨t1, t2, t3, t4⟩, -⟩ := hw.gen _ (show p.env.find? (g6.A.name cj) = _ by rw [u6.A.name]; exact hct5)
  refine wp_ev hw.ix (wp_ev m4 (wp_popS (cA h6 (sc_instlv_wp K.ctx K.hY K.hS hG.clt K.hφ h6.dec t2 t1 j1) fun s7 g7 r7 h7 u7 e7 => ?_)))
  have hT0 : lf (g6.A.inst I) cvj.type = cvj.type.instantiateLevelParams cvj.levelParams (g.A.lvls us) := by rw [j2]; exact NM.Inst.mk'_inst _ lvl
  have lT0 := lf_leaves (I := g6.A.inst I) (show cvj.type.hasFvar = false from t3)
  obtain ⟨v, v1, v2⟩ := h7.inv.rdG hC e7
  refine wp_ev v1 (wp_ite (fun _ => wp_throw (bad h7)) fun q => ?_)
  have e7 : g7.D r7 = some (lf (g6.A.inst I) cvj.type) := e7
  have v2 : v >>> (16 : Nat) = nw (NM.rng (lf (g6.A.inst I) cvj.type)) := v2
  rw [v2] at q
  have rT0 : NM.rng (lf (g6.A.inst I) cvj.type) = 0 := (nw_iff (b := 0) (by have := NM.rng_le (lf (g6.A.inst I) cvj.type); omega) (by decide)).1 (Classical.not_not.1 q)
  rw [hT0] at e7 lT0 rT0
  generalize hTT : cvj.type.instantiateLevelParams cvj.levelParams (g.A.lvls us) = T0 at *
  have u7 := u5.trans (u6.trans u7)
  have hrl7 := hrl _ _ h7.inv u7.A.name
  refine wp_ev hrl7.nf.1 (wp_popS ?_)
  have vM : ∀ k, k ≤ Ms.length → ∀ j, j < k → Sb op (argV Ms k j) := fun k hk j hj => sMs _ (argV_mem hk j hj)
  refine wp_sr (fun vs s' => ∃ ty E g8, vs = nw Ms.length :: nw ty :: nw I :: nw Ms.length :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g8 ∧ Up g g8 ∧ g8.D ty = some E ∧ NM.rng E ≤ Ms.length ∧ NM.rng E < 65535 ∧ E.fvarLeaves = [] ∧
      Der p.env (.certs T0 Ms) ∧ piResidual T0 Ms = some (ins (argV Ms Ms.length) Ms.length E 0)) _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ k ty E g8, vs = nw Ms.length :: nw ty :: nw I :: nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ k ≤ Ms.length ∧ At p R φ N s' g8 ∧ Up g g8 ∧ g8.D ty = some E ∧ NM.rng E ≤ k ∧ NM.rng E < 65535 ∧ E.fvarLeaves = [] ∧
      (Der p.env (.certs (ins (argV Ms k) k E 0) (Ms.drop k)) → Der p.env (.certs T0 Ms)) ∧ piResidual T0 Ms = piResidual (ins (argV Ms k) k E 0) (Ms.drop k)) ?_
      ⟨0, r7, T0, g7, by show (nw cnP + nw rl.nfields) :: _ = _; rw [nw_add, ← lM]; rfl, Nat.zero_le _, h7, u7, e7, Nat.le_of_eq rT0, by rw [rT0]; decide, lT0, by rw [ins_zero]; exact id, by rw [ins_zero]; rfl⟩) ?_
  · clear h7 hrl7
    rintro _ s8 ⟨k, ty, E, g8, rfl, k1, h8, u8, e8, r1, r2, r3, c1, c2⟩
    refine ⟨if nw k < nw Ms.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw k < nw Ms.length := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : k = Ms.length := by omega
      rw [List.drop_length] at c1 c2
      exact ⟨ty, E, g8, rfl, h8, u8, e8, r1, r2, r3, c1 .certsNil, c2⟩
    have hi : k < Ms.length := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have h8 := h8.dec
    revert h8; generalize s8.dec = s8; intro h8
    obtain ⟨tg, _, _, _, rr, t1, -, -, -, x1, -⟩ := h8.inv.dec hC e8
    refine wp_ev x1 (wp_ite (fun _ => wp_pure (Bo.no h8 u8)) fun q => ?_)
    obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
    obtain ⟨D, C, rfl⟩ : ∃ D C, E = .forallE D C := by cases rr with | pi => exact ⟨_, _, rfl⟩
    clear rr
    obtain ⟨-, d0, _, x2, -, dD, -⟩ := h8.inv.rdPi hC e8
    have hg : Ms[k]? = some (Ms[k]'hi) := List.getElem?_eq_getElem hi
    have sM := sMs _ (List.getElem_mem hi)
    generalize Ms[k]'hi = A at hg sM
    obtain ⟨n1, p1, p1'⟩ := (dge h8.r).ldr hC hg
    rw [lA] at p1
    obtain ⟨⟨rD1, rD2⟩, rC1, rC2⟩ : (NM.rng D ≤ k ∧ NM.rng D < 65535) ∧ NM.rng C ≤ k + 1 ∧ NM.rng C < 65535 := by
      have := NM.rng_le C
      have e : NM.rng (.forallE D C) = max (NM.rng D) (NM.rng C - 1 + NM.rng C / 65535) := rfl
      rw [e] at r1 r2; omega
    obtain ⟨lD, lC⟩ : D.fvarLeaves = [] ∧ C.fvarLeaves = [] := by rw [Expr.fvarLeaves] at r3; exact List.append_eq_nil_iff.1 r3
    have arb : ∀ m g', R m g' → Arb m g'.D (b + 4 * mI) k (argV Ms k) := fun m g' h => by rw [← lA]; exact (dge h).right k1
    refine wp_ev p1 (wp_ev x2 (wp_sr (fun vs s' => ∃ g9, vs = nw Ms.length :: nw ty :: nw I :: nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g9 ∧ Up g8 g9 ∧ Der p.env (.chk A (ins (argV Ms k) k D 0))) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_))
    · refine wp_callN h8.clk (fun hc => (ih _ hc).ca R op t hG _ _ n1 _ (b + 4 * mI) k 0 A D (argV Ms k) NM.Inst.id h8.dc p1' sM dD arb (vM k k1) rD1 rD2 (by rw [lD]; exact fun _ h => nomatch h) (.inl ⟨rfl, rfl⟩) fun h => absurd rfl h) ?_
      rintro _ s9 _ ⟨g9, h9, u9, d9⟩
      rw [inl_id] at d9
      exact wp_pure ⟨g9, rfl, h9.le h8.dec.clk, u9, d9⟩
    rintro _ s9 ⟨g9, rfl, h9, u9, d9⟩
    obtain ⟨-, _, c0, -, y3, -, z2, -⟩ := h9.inv.rdPi hC (u9.D _ _ e8)
    refine wp_ev y3 (wp_pure ⟨k + 1, c0, C, g9, ?_, hi, h9, u8.trans u9, z2, rC1, rC2, lC, fun h => c1 ?_, ?_⟩)
    · show _ :: _ :: _ :: (nw k + 1) :: _ = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    · rw [drop_get hg]
      refine .certsCons d9 ?_
      rw [Nat.zero_add, ← tele_ins hg fun x h => (sMs x h).1]; exact h
    · rw [c2, drop_get hg, tele_ins hg fun x h => (sMs x h).1]; rfl
  clear h7 hrl7 h5 h6 hw
  rintro _ s8 ⟨ty, E, g8, rfl, h8, u8, e8, r1, r2, r3, c1, c2⟩
  -- the arguments of its result
  have sR : Sb op (ins (argV Ms Ms.length) Ms.length E 0) := by
    refine ⟨Nat.le_zero.1 (rng_ins (fun j hj => (vM _ (Nat.le_refl _) j hj).1) r2 (by omega)).2, fun l q => ?_⟩
    rcases leaves_ins _ 0 q with q | ⟨j, hj, q⟩
    · rw [r3] at q; exact nomatch q
    · exact (vM _ (Nat.le_refl _) j hj).2 l q
  obtain ⟨w, w1, w2, w3⟩ := hrc h8.inv u8.A.name
  refine wp_ev w1 (wp_ev w2 (wp_ev w1 (wp_ev w3 (wp_popS (wp_sr (fun _ s' => ∃ g9, At p R φ N s' g9 ∧ Up g g9 ∧ (mI ≠ rP → Der p.env (.cvl ((ins (argV Ms Ms.length) Ms.length E 0).getAppArgs.drop cnP) (As.drop rP)))) _ (by exact fun _ _ h => h) ?_ ?_)))))
  rotate_left
  · rintro _ s9 ⟨g9, h9, u9, d9⟩
    exact wp_pure ⟨g9, h9, u9, fun _ => ⟨true, _, .inl rfl, fun _ => lvq, fun _ => hcvl, fun _ => by rw [hTT]; exact c1, fun _ _ => by rw [hTT]; exact c2, fun _ => d9⟩⟩
  refine wp_ite (fun q => ?_) fun q => wp_pure ⟨g8, h8, u8, fun c => absurd ((nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)) c⟩
  have arb : Arb s8.dec.mem g8.D (b + 4 * mI) Ms.length (argV Ms Ms.length) := by rw [← lA]; exact (dge h8.dec.r).right (Nat.le_refl _)
  refine wp_sr (fun vs s' => ∃ z g9, vs = nw rP :: nw mI :: nw Ms.length :: nw z :: nw I :: nw Ms.length :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p R φ N s' g9 ∧ Up g g9 ∧ g9.D z = some (ins (argV Ms Ms.length) Ms.length E 0)) _ (by exact fun _ _ h => h) ?_ ?_
  · exact cA h8 (sc_inst_wp K.ctx K.hY K.hS hG.cl.cla K.hφ h8.dec e8 arb r2 r1) fun s9 g9 r9 h9 u9 e9 => wp_pure ⟨r9, g9, rfl, h9, u8.trans u9, e9⟩
  clear h8 arb
  rintro _ s9 ⟨z, g9, rfl, h9, u9, e9⟩
  generalize ins (argV Ms Ms.length) Ms.length E 0 = Rs at e9 sR c2
  refine wp_ev (ld_top K hG h9.r) (wp_popS (args1_wp K hG h9 e9 fun s10 h10 ar10 len10 => wp_ite (fun _ => wp_pure (Bo.no (back' K hG h9 h10) u9)) fun q => ?_))
  have q : nw Rs.getAppArgs.length = nw cnP + (nw mI - nw rP) := Classical.not_not.1 q
  rw [nw_sub rPm (by omega), nw_add] at q
  have hn : Rs.getAppArgs.length = cnP + (mI - rP) := (nw_iff (by omega) (by omega)).1 q
  show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t + (nw Rs.getAppArgs.length + 2) <<< (2 : Nat) &&& 18446744073709551608)) _) _ _ _
  rw [round8 (by omega) (by omega)]
  have hss := hG.ss _ _ h9.r
  generalize hT' : (t + 4 * (Rs.getAppArgs.length + 2)) / 8 * 8 = T'
  refine top_wp K (by rw [hss]; omega) h10 (t' := T') (by rw [hss]; omega) (by omega) fun s11 h11 e11 => wp_popS ?_
  have ar11 : Args s11.mem g9.D t Rs.getAppArgs := ar10.cp fun k a b => e11 k (by omega) (by omega)
  have hG' : Cg (Nst s9.mem g9 T' [] s11.mem g9) op T' := by rw [← (hG.op _ _ h9.r).1, ← List.append_nil g9.op]; exact Nst.cg ⟨by omega, by omega, by omega⟩
  refine wp_sr (fun vs s' => ∃ k g12, vs = nw Rs.getAppArgs.length :: nw t :: nw rP :: nw mI :: nw Ms.length :: nw z :: nw I :: nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ At p (Nst s9.mem g9 T' [] s11.mem g9) φ N s' g12 ∧
      Der p.env (.cvl (Rs.getAppArgs.drop cnP) (As.drop rP))) _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ k g12, vs = nw Rs.getAppArgs.length :: nw t :: nw rP :: nw mI :: nw Ms.length :: nw z :: nw I :: nw k :: nw cmp :: [nw r, nw i, nw rec, nw cj, nw us, nw mj, nw b, nw (b + 4 * mI), nw cnP] ∧ k ≤ mI - rP ∧ At p (Nst s9.mem g9 T' [] s11.mem g9) φ N s' g12 ∧
      ∀ (j : Nat) (x y : Expr), j < k → Rs.getAppArgs[cnP + j]? = some x → As[rP + j]? = some y → Der p.env (.cv x y)) ?_ ⟨0, g9, rfl, Nat.zero_le _, h11, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
  · clear h10 h11
    rintro _ s12 ⟨k, g12, rfl, k1, h12, hk⟩
    refine ⟨if nw k < nw mI - nw rP then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw k < nw mI - nw rP := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_sub rPm (by omega), nw_lt (by omega) (by omega)] at this
      obtain rfl : k = mI - rP := by omega
      refine ⟨_, g12, rfl, h12, cvl_of (by rw [List.length_drop, List.length_drop]; omega) fun j x y h1 h2 => ?_⟩
      rw [List.getElem?_drop] at h1 h2
      exact hk j x y (by have := (List.getElem?_eq_some_iff.1 h1).1; omega) h1 h2
    have hi : nw k < nw mI - nw rP := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_sub rPm (by omega), nw_lt (by omega) (by omega)] at hi
    have h12 := h12.dec
    revert h12; generalize s12.dec = s12; intro h12
    have hl : rP + k < (As ++ Ms).length := by rw [List.length_append]; omega
    obtain ⟨n1, p1, p1'⟩ := (h12.r.args ar11 (by omega) (by omega)).ld hC (List.getElem?_eq_getElem (show cnP + k < Rs.getAppArgs.length by omega))
    obtain ⟨n2, p2, p2'⟩ := (hargs_up K hG h9 h12 hargs).ld hC (List.getElem?_eq_getElem hl)
    rw [← nw_add] at p1 p2
    have sx := sR.sub ((rng_args sR.1).2 _ (List.getElem_mem (show cnP + k < Rs.getAppArgs.length by omega))) (leaves_args _ (List.getElem_mem _))
    refine wp_ev p1 (wp_ev p2 (cBo h12 (fun hc => (ih _ hc).eq _ op T' hG' _ _ n1 n2 _ _ h12.dc p1' p2' sx (hSb _ (List.getElem_mem hl))) fun ok s13 g13 h13 u13 e13 => wp_ite (fun _ => ?_) fun qk => wp_pure ⟨k + 1, g13, ?_, hi, h13, fun j x y h1 h2 h3 => ?_⟩))
    · exact out_wp K hG h9 h13 fun s14 h14 u14 => wp_pure (Bo.no h14 (u9.trans u14))
    · show _ :: _ :: _ :: _ :: _ :: _ :: _ :: (nw k + 1) :: _ = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    · by_cases e : j = k
      · subst e
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h2
        have e13 := e13 qk
        rw [List.getElem_append_left (by omega)] at e13
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h3
        exact e13
      · exact hk j x y (by omega) h2 h3
  clear h11 h10
  rintro _ s12 ⟨k, g12, rfl, h12, d12⟩
  exact out_wp K hG h9 h12 fun s14 h14 u14 => wp_pure ⟨g12, h14, u9.trans u14, fun _ => d12⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_certs
