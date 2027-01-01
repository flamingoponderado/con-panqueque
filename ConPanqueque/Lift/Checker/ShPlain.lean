import ConPanqueque.Lift.Checker.ShRead

/-!
# the plain walks

`sc_ip`, `sc_ipl`, `sc_lp` and `sc_lpl` build a term with something in the place of its loose variables and remember nothing.  They have one text
(**`plP`**) but for how a part is dealt with (`B`), and one proof (**`plP_wp`**): the walk `f` has to go through the constructors (`Hom`), and a part has
to be done rightly (`PartOk`).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- A call, the clock in view. -/
theorem wp_callN {σ α : Type} {m : PM σ W} {k : W → PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} {Q' : W → St σ → Prop} {N : Nat} (hN : s.clock ≤ N) (h : s.dec.clock < N → wp m Q' X s.dec)
    (hk : ∀ w s', s'.clock ≤ N → Q' w s' → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s := by
  by_cases h0 : s.clock = 0
  · unfold wp; simp only [PM.call, ite_eq_left h0]; trivial
  have hd : s.dec.clock = s.clock - 1 := rfl
  exact wp_call (Sat.mono (h (by omega)) (Nat.le_refl _) (fun w s' hc hq => hk w s' (by omega) hq) fun _ _ _ _ x => wp_throw x)

theorem wp_pos {σ α : Type} {c : Prop} [Decidable c] {m n : PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : c) (hm : wp m Q X s) : wp (if c then m else n) Q X s := by rw [ite_eq_left h]; exact hm
theorem wp_neg {σ α : Type} {c : Prop} [Decidable c] {m n : PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : ¬ c) (hn : wp n Q X s) : wp (if c then m else n) Q X s := by rw [ite_eq_right h]; exact hn

/-- What answers does not go on. -/
theorem wp_ret_seq {σ : Type} {m : PM σ SR} {K : List W → PM σ SR} {Q : W → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (retQ Q) X s) : wp m (seqQ K (retQ Q) X) X s :=
  h.imp (fun r s' hr => by cases r <;> first | exact hr | exact hr.elim) fun _ _ _ x => x

/-- The walk `f` goes through the constructors. -/
structure Hom (f : Expr → Nat → Expr) : Prop where
  app : ∀ F X k, f (.app F X) k = .app (f F k) (f X k)
  lam : ∀ T B k, f (.lam T B) k = .lam (f T k) (f B (k + 1))
  pi : ∀ T B k, f (.forallE T B) k = .forallE (f T k) (f B (k + 1))
  letE : ∀ T V B k, f (.letE T V B) k = .letE (f T k) (f V k) (f B (k + 1))
  proj : ∀ s i E k, f (.proj s i E) k = .proj s i (f E k)

/-- What is asked of a term under `k` binders holds of its parts. -/
structure Dn (Bd : Expr → Nat → Prop) : Prop where
  app : ∀ {F X k}, Bd (.app F X) k → Bd F k ∧ Bd X k
  lam : ∀ {T B k}, Bd (.lam T B) k → Bd T k ∧ Bd B (k + 1)
  pi : ∀ {T B k}, Bd (.forallE T B) k → Bd T k ∧ Bd B (k + 1)
  letE : ∀ {T V B k}, Bd (.letE T V B) k → Bd T k ∧ Bd V k ∧ Bd B (k + 1)
  proj : ∀ {s i E k}, Bd (.proj s i E) k → Bd E k

section
variable {σ : Type}

/-- **Where a walk is**: the invariant, and how far it is from where it began (`R`, a relation closed under quiet steps). -/
structure At (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (s : St σ) (g : Gs) : Prop where
  inv : Inv p s.mem g
  r : R s.mem g
  ffi : SameF φ s.ffi
  clk : s.clock ≤ N

/-- `R` is closed under quiet steps. -/
def Clo (R : (W → W) → Gs → Prop) : Prop := ∀ m m' g g', R m g → Stq m m' g g' → R m' g'

/-- `R` is closed under steps that may use the scratch stack above the top. -/
structure Clu (R : (W → W) → Gs → Prop) : Prop where
  cl : ∀ m m' g g', R m g → Stu m m' g g' → R m' g'
  tp : ∀ m g, R m g → Tp m
instance {R : (W → W) → Gs → Prop} : CoeFun (Clu R) (fun _ => ∀ m m' g g', R m g → Stu m m' g g' → R m' g') := ⟨Clu.cl⟩
theorem Clu.clo {R : (W → W) → Gs → Prop} (h : Clu R) : Clo R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.stw.stu

/-- The same, and the parameters in `S` may be set. -/
structure ClT (S : Nat → Prop) (R : (W → W) → Gs → Prop) : Prop where
  cl : ∀ m m' g g', R m g → Stp m m' g g' → (∀ k, Par k → ¬ S k → m' (nw k) = m (nw k)) → R m' g'
  tp : ∀ m g, R m g → Tp m
instance {S : Nat → Prop} {R : (W → W) → Gs → Prop} : CoeFun (ClT S R) (fun _ => ∀ m m' g g', R m g → Stp m m' g g' → (∀ k, Par k → ¬ S k → m' (nw k) = m (nw k)) → R m' g') := ⟨ClT.cl⟩
theorem ClT.clu {S : Nat → Prop} {R : (W → W) → Gs → Prop} (h : ClT S R) : Clu R := ⟨fun m m' g g' h1 h2 => h m m' g g' h1 h2.toStp fun k hk _ => h2.par k hk, h.tp⟩

/-- `R` is closed under every step. -/
def Clp (R : (W → W) → Gs → Prop) : Prop := ∀ m m' g g', R m g → Stp m m' g g' → R m' g'
theorem Clp.clt {S : Nat → Prop} {R : (W → W) → Gs → Prop} (h : Clp R) (ht : ∀ m g, R m g → Tp m) : ClT S R := ⟨fun m m' g g' h1 h2 _ => h m m' g g' h1 h2, ht⟩
theorem Clp.clu {R : (W → W) → Gs → Prop} (h : Clp R) (ht : ∀ m g, R m g → Tp m) : Clu R := ⟨fun m m' g g' h1 h2 => h m m' g g' h1 h2.toStp, ht⟩

/-- More terms. -/
structure Up (g g' : Gs) : Prop where
  D : Le g.D g'.D
  A : g.A.Ext g'.A

theorem Up.refl (g : Gs) : Up g g := ⟨Le.refl _, Atoms.Ext.refl _⟩
theorem Up.trans {g g' g'' : Gs} (h : Up g g') (h' : Up g' g'') : Up g g'' := ⟨h.D.trans h'.D, h.A.trans h'.A⟩
theorem Stp.up {m m' : W → W} {g g' : Gs} (h : Stp m m' g g') : Up g g' := ⟨h.D, h.A⟩

/-- **The answer of a walk** that is at `g`: the number of `e`. -/
def Ans (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : Expr) (w : W) (s' : St σ) : Prop :=
  ∃ g' n, w = nw n ∧ g'.D n = some e ∧ At p R φ N s' g' ∧ Up g g'

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

theorem Ans.up {g g' : Gs} {e : Expr} {w : W} {s' : St σ} (h : Ans p R φ N g' e w s') (hu : Up g g') : Ans p R φ N g e w s' :=
  let ⟨g2, n, h1, h2, h3, h4⟩ := h; ⟨g2, n, h1, h2, h3, hu.trans h4⟩

theorem Ans.le {N' : Nat} {g : Gs} {e : Expr} {w : W} {s' : St σ} (h : Ans p R φ N' g e w s') (hN : N' ≤ N) : Ans p R φ N g e w s' :=
  let ⟨g2, n, h1, h2, h3, h4⟩ := h; ⟨g2, n, h1, h2, ⟨h3.inv, h3.r, h3.ffi, Nat.le_trans h3.clk hN⟩, h4⟩

theorem At.dec {s : St σ} {g : Gs} (h : At p R φ N s g) : At p R φ N s.dec g := ⟨h.inv, h.r, h.ffi, Nat.le_trans (Nat.sub_le _ _) h.clk⟩

/-- **A term is made** and given back. -/
theorem wp_mk (hR : Clo R) {m : PM σ W} {s : St σ} {g : Gs} {e : Expr} (hA : At p R φ N s g) (h : wp m (Mk p s.dec g e) X s.dec) {k : W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ w s', Ans p R φ N g e w s' → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => h) fun w s' hc ⟨g', n, h1, h2, h3, h4, h5⟩ => hk w s' ⟨g', n, h1, h2, ⟨h3, hR _ _ _ _ hA.r h4, ?_, hc⟩, h4.toStp.up⟩
  rw [h5]; exact hA.ffi

/-! ## The text -/

/-- **The text of a plain walk** (`e` is `a0`, where the value of the variable 0 would be `a1`, the binders passed and one, times 2^16, `a2`; then the
levels).  `B q K lv adr x k`: the part at `adr`, pushed on `x`; `L x k`: a loose variable, or on with `k`; `dq`: the size of a value. -/
noncomputable def plP (C : Ctx) (B : W → W → W → W → List W → (List W → PM σ SR) → PM σ SR) (L : List W → (List W → PM σ SR) → PM σ SR) (dq : W) (a0 a1 a2 : W) (tl : List W) : PM σ W :=
  PM.ev (fun x => ld8 C x.mem (a0 <<< (4 : Nat) + 12)) fun v =>
      ((if v = 4 then
              B a1 a2 (tl.getD 0 0) (a0 <<< (4 : Nat)) (v :: a0 <<< (4 : Nat) :: a0 :: a1 :: a2 :: tl) fun x =>
                B (x.getD 4 0) (x.getD 5 0) (x.getD 6 0) (x.getD 2 0 + 4) x fun x =>
                  if 2290089984 ≤ x.getD 1 0 then (Nm.l_sn_app C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
                  else
                    if 2290089984 ≤ x.getD 0 0 then (Nm.l_sn_app C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
                    else (Nm.l_sc_mka C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
            else PM.pure (SR.norm (v :: a0 <<< (4 : Nat) :: a0 :: a1 :: a2 :: tl))).seqS
          fun x =>
          L x fun x =>
            if (65520 : W) <<< (16 : Nat) ≤ x.getD 4 0 then PM.throw (nm [69, 114, 114]) 22
            else
              (if x.getD 0 0 = 12 then
                    B (x.getD 3 0) (x.getD 4 0) (x.getD 5 0) (x.getD 1 0 + 4) x fun x =>
                      PM.ev (fun s => ld32 C s.mem (x.getD 2 0)) fun y =>
                        PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + 8)) fun y_1 => (Nm.l_sc_mk C 12 y (x.getD 0 0) y_1).call (fun w => PM.pure (SR.retv w)) PM.throw
                  else PM.pure (SR.norm x)).seqS
                fun x =>
                B (x.getD 3 0) (x.getD 4 0) (x.getD 5 0) (x.getD 1 0) x fun x =>
                  (if x.getD 1 0 = 7 then
                        B (x.getD 4 0) (x.getD 5 0) (x.getD 6 0) (x.getD 2 0 + 4) x fun x =>
                          B (x.getD 5 0 + dq) (x.getD 6 0 + 65536) (x.getD 7 0) (x.getD 3 0 + 8) x fun x =>
                            (Nm.l_sc_mk C 7 (x.getD 2 0) (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
                      else PM.pure (SR.norm x)).seqS
                    fun x =>
                    B (x.getD 4 0 + dq) (x.getD 5 0 + 65536) (x.getD 6 0) (x.getD 2 0 + 4) x fun x =>
                      (Nm.l_sc_mk C (x.getD 2 0) (x.getD 1 0) (x.getD 0 0) 0).call (fun w => PM.pure (SR.retv w)) PM.throw).retS

/-- The word `K` of the program. -/
@[irreducible] def kk (k : Nat) : W := nw (65536 * (k + 1))

/-- **A part (its number is below `L`) is done rightly.** -/
def PartOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (L : Nat) (q : Nat → W) (lv : W)
    (B : W → W → W → W → List W → (List W → PM σ SR) → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr) (adr : W) (x : List W) (K : List W → PM σ SR) (Q : W → St σ → Prop), At p R φ N s g → k < 65520 → ld32 p.C s.mem adr = some (nw n) → g.D n = some E → Bd E k → n < L →
    (∀ w s', Ans p R φ N g (f E k) w s' → wp (K (w :: x)) (retQ Q) X s') → wp (B (q k) (kk k) lv adr x K) (retQ Q) X s

/-- **A loose variable is looked up rightly**, anything else goes on. -/
structure LeafOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (q : Nat → W) (L : List W → (List W → PM σ SR) → PM σ SR) : Prop where
  var : ∀ (s : St σ) (g : Gs) (k n i : Nat) (y : W) (tl : List W) (K : List W → PM σ SR), At p R φ N s g → g.D n = some (.bvar i) → k ≤ i → k < 65520 → Bd (.bvar i) k → wp (L (1 :: y :: nw n :: q k :: tl) K) (retQ (Ans p R φ N g (f (.bvar i) k))) X s
  other : ∀ (s : St σ) (t : W) (x : List W) (K : List W → PM σ SR) (Q : W → St σ → Prop), t ≠ 1 → wp (K (t :: x)) (retQ Q) X s → wp (L (t :: x) K) (retQ Q) X s

theorem plP_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) {Bd : Expr → Nat → Prop} (hD : Dn Bd) {q : Nat → W} {lv dq : W} (hq : ∀ k, q k + dq = q (k + 1))
    {B : W → W → W → W → List W → (List W → PM σ SR) → PM σ SR} {L : List W → (List W → PM σ SR) → PM σ SR} {M : Nat} (hB : PartOk p R φ N X f Bd M q lv B) (hL : LeafOk p R φ N X f Bd q L) {tl : List W} (hl : tl.getD 0 0 = lv)
    {s : St σ} {g : Gs} (hA : At p R φ N s g) {n k : Nat} {E : Expr} (hn : g.D n = some E) (hk : k < 65520) (hr : k + 1 ≤ NM.rng E) (hb : Bd E k) (hM : n < M) :
    wp (plP p.C B L dq (nw n) (q k) (kk k) tl) (Ans p R φ N g (f E k)) X s := by
  have hC := hY.dm
  have hk1 : kk k + 65536 = kk (k + 1) := by unfold kk; rw [show (65536 : W) = nw 65536 from rfl, nw_add]; congr 1
  have hcap : ¬ (65520 : W) <<< (16 : Nat) ≤ kk k → k + 1 < 65520 := by
    unfold kk; rw [show (65520 : W) <<< (16 : Nat) = nw 4293918720 from rfl, nw_le (by omega) (by omega)]; omega
  have ok : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → DropOk s'.ffi relName := fun h => hφ.same h.ffi
  unfold plP
  cases E with
  | fvar | sort | const | lit => simp [NM.rng] at hr
  | bvar i =>
    obtain ⟨e1, e2, e3⟩ := hA.inv.rdBvar hC hn
    refine wp_ev e1 (wp_retS (wp_seqS ?_))
    exact wp_neg (by decide) (wp_pure (hL.var s g k n i _ _ _ hA hn (by simp only [NM.rng] at hr; omega) hk hb))
  | app F Y =>
    obtain ⟨e1, a, b, c, a1, a2, a3, d1, d2, d3, lt, -⟩ := hA.inv.rdApp hC hn
    obtain ⟨b1, b2⟩ := hD.app hb
    rw [hl, hH.app]
    refine wp_ev e1 (wp_retS (wp_seqS (wp_pos rfl (wp_ret_seq ?_))))
    refine hB s g k a F _ _ _ _ hA (by omega) a1 d1 b1 (by omega) ?_
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt'⟩ := x2.inv.rdApp hC (x3.D _ _ hn)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show tl.getD 0 0 = lv from hl]
    refine hB s1 g1 k b' Y _ _ _ _ x2 (by omega) a2' d2' b2 (by omega) ?_
    rintro _ s2 ⟨g2, y, rfl, y1, y2, y3⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have x1' := y3.D _ _ x1
    have rx := (y2.inv.rows.Rng x1').ad; have ry := (y2.inv.rows.Rng y1).ad
    have lx := y2.inv.lt_sn x1'; have ly := y2.inv.lt_sn y1
    have fx := y2.inv.rows.fv _ _ x1'; have fy := y2.inv.rows.fv _ _ y1
    have fin : ∀ w s', Ans p R φ N g2 (.app (f F k) (f Y k)) w s' → wp (PM.pure (SR.retv w)) (retQ (Ans p R φ N g (.app (f F k) (f Y k)))) X s' := fun w s' h => wp_pure (h.up (x3.trans y3))
    have big : N3 ≤ x ∨ N3 ≤ y → wp ((Nm.l_sn_app p.C (nw x) (nw y)).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Ans p R φ N g (.app (f F k) (f Y k)))) X s2 := fun hc => by
      refine wp_mk hR y2 ?_ fin
      rw [sn_app_eq]
      exact app_wp hY (.inr ⟨rfl, rfl⟩) y2.dec.inv (ok y2.dec) x1' y1 lx.2.1 ly.2.1 (by simp only [kN]; omega) ⟨fun _ => by simp only [Expr.hasFvar, Bool.or_eq_true, ← fx, ← fy]; omega, fun _ => rfl⟩
    refine wp_ite (fun c => big (.inl ((nw_le (by omega) (by omega)).1 c))) fun _ => wp_ite (fun c => big (.inr ((nw_le (by omega) (by omega)).1 c))) fun _ => ?_
    exact wp_mk hR y2 (sc_mka_wp hY hS y2.dec.inv (ok y2.dec) x1' y1) fin
  | proj sn i E =>
    obtain ⟨e1, -, a, b, a1, a2, a3, d1, d2, d3, lt⟩ := hA.inv.rdProj hC hn
    have b1 := hD.proj hb
    refine wp_ev e1 ?_
    refine wp_retS ?_
    refine wp_seqS ?_
    rw [hH.proj]
    refine wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (hL.other _ _ _ _ _ (nw_ne (by decide) (by decide) (by decide)) ?_))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (ok hA))) fun _ => wp_seqS (wp_pos rfl (wp_ret_seq ?_))
    refine hB s g k b E _ _ _ _ hA (by omega) a2 d3 b1 (by omega) ?_
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, i32, a', b', a1', -, a3', d1', d2', -⟩ := x2.inv.rdProj hC (x3.D _ _ hn)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev a1' (wp_ev a3' (wp_mk hR x2 (e := .proj sn i (f E k)) ?_ fun w s' h => wp_pure (h.up x3)))
    rw [d2']; exact mkProj_wp hY hS x2.dec.inv (ok x2.dec) d1' i32 x1
  | lam T Bo =>
    obtain ⟨e1, a, b, a1, a2, d1, d2, lt, -⟩ := hA.inv.rdLam hC hn
    obtain ⟨b1, b2⟩ := hD.lam hb
    refine wp_ev e1 ?_
    refine wp_retS ?_
    refine wp_seqS ?_
    rw [hH.lam]
    refine wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (hL.other _ _ _ _ _ (nw_ne (by decide) (by decide) (by decide)) ?_))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (ok hA))) fun c => wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure ?_))
    simp only [seqQ, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine hB s g k a T _ _ _ _ hA (by omega) a1 d1 b1 (by omega) ?_
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -, lt'⟩ := x2.inv.rdLam hC (x3.D _ _ hn)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure ?_))
    simp only [seqQ, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl, hq, hk1]
    refine hB s1 g1 (k + 1) b' Bo _ _ _ _ x2 (hcap c) a2' d2' b2 (by omega) ?_
    rintro _ s2 ⟨g2, y, rfl, y1, y2, y3⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact wp_mk hR y2 (mkLam_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => wp_pure (h.up (x3.trans y3))
  | forallE T Bo =>
    obtain ⟨e1, a, b, a1, a2, d1, d2, lt, -⟩ := hA.inv.rdPi hC hn
    obtain ⟨b1, b2⟩ := hD.pi hb
    refine wp_ev e1 ?_
    refine wp_retS ?_
    refine wp_seqS ?_
    rw [hH.pi]
    refine wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (hL.other _ _ _ _ _ (nw_ne (by decide) (by decide) (by decide)) ?_))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (ok hA))) fun c => wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure ?_))
    simp only [seqQ, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine hB s g k a T _ _ _ _ hA (by omega) a1 d1 b1 (by omega) ?_
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -, lt'⟩ := x2.inv.rdPi hC (x3.D _ _ hn)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure ?_))
    simp only [seqQ, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl, hq, hk1]
    refine hB s1 g1 (k + 1) b' Bo _ _ _ _ x2 (hcap c) a2' d2' b2 (by omega) ?_
    rintro _ s2 ⟨g2, y, rfl, y1, y2, y3⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact wp_mk hR y2 (mkPi_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => wp_pure (h.up (x3.trans y3))
  | letE T V Bo =>
    obtain ⟨e1, a, b, c0, a1, a2, a3, d1, d2, d3, lt, -⟩ := hA.inv.rdLet hC hn
    obtain ⟨b1, b2, b3⟩ := hD.letE hb
    refine wp_ev e1 ?_
    refine wp_retS ?_
    refine wp_seqS ?_
    rw [hH.letE]
    refine wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (hL.other _ _ _ _ _ (nw_ne (by decide) (by decide) (by decide)) ?_))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (ok hA))) fun c => wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure ?_))
    simp only [seqQ, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine hB s g k a T _ _ _ _ hA (by omega) a1 d1 b1 (by omega) ?_
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt', -⟩ := x2.inv.rdLet hC (x3.D _ _ hn)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hl]
    refine wp_seqS (wp_pos rfl (wp_ret_seq ?_))
    refine hB s1 g1 k b' V _ _ _ _ x2 (by omega) a2' d2' b2 (by omega) ?_
    rintro _ s2 ⟨g2, y, rfl, y1, y2, y3⟩
    obtain ⟨-, a'', b'', c'', -, -, a3', -, -, d3', -, -, lt''⟩ := y2.inv.rdLet hC (y3.D _ _ (x3.D _ _ hn))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hl, hq, hk1]
    refine hB s2 g2 (k + 1) c'' Bo _ _ _ _ y2 (hcap c) a3' d3' b3 (by omega) ?_
    rintro _ s3 ⟨g3, z, rfl, z1, z2, z3⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact wp_mk hR z2 (mkLet_wp hY hS z2.dec.inv (ok z2.dec) (z3.D _ _ (y3.D _ _ x1)) (z3.D _ _ y1) z1) fun w s' h => wp_pure (h.up ((x3.trans y3).trans z3))
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.plP_wp
