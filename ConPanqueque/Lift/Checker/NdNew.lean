import ConPanqueque.Lift.Checker.NdPush

/-!
# `nd_new`

A new node: its row, flags, range, mask and parameter set.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

/-! ### Lists of levels -/

/-- A list id that stands for levels of the store. -/
def LvL (A : Atoms) (j : Nat) : Prop := ∃ xs : List Nat, (∀ x ∈ xs, x < A.nl) ∧ A.lvls j = xs.map A.lvl

theorem Reps_ls0 {C : Ctx} {m : W → W} {A : Atoms} (h : Reps C m A) : A.nls ≤ 2 ^ 26 ∧ A.lvls 0 = [] := by
  obtain ⟨r, P, -, h26, hL, -⟩ := h.ls
  refine ⟨Nat.le_of_lt h26, ?_⟩
  obtain ⟨r1, r2⟩ := hL.r0
  rcases hL.den 0 hL.pos with ⟨-, -, c⟩ | ⟨c, -⟩
  · rw [c, r2]; rfl
  · rw [r1] at c; exact nomatch c

theorem Reps_lsAt {C : Ctx} {m : W → W} {A : Atoms} (h : Reps C m A) {j : Nat} (hj : j < A.nls) (hv : LvL A j) :
    ld8 C m (LLA j + 8) = some (bitL (A.lvls j)) ∧ (0 < j → ∃ off l, LsAt C m A j off l) := by
  obtain ⟨r, P, -, h26, hL, -⟩ := h.ls
  have hR := hL.rows j hj
  have hP := hL.cap
  obtain ⟨xs, x1, x2⟩ := hv
  have hd : (r j).nm = false ∧ (∀ x ∈ (r j).l, x < A.nl) ∧ A.lvls j = (r j).l.map A.lvl := by
    rcases hL.den j hj with c | ⟨-, p, p1, p2, p3⟩
    · exact c
    · exfalso
      have hp : ConLeche.Level.param p ∈ xs.map A.lvl := by
        rw [← x2, p3]; exact List.mem_replicate.2 ⟨fun c => p2 (List.eq_nil_of_length_eq_zero c), rfl⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hp
      obtain ⟨t, y, z, -, -, -, hd⟩ := h.lv.row (x1 x hx) (by rw [e]; exact fun c => nomatch c)
      rw [e] at hd
      rcases hd with ⟨-, -, -, c⟩ | ⟨-, -, -, c⟩ | ⟨-, -, -, c⟩ | ⟨-, -, -, c⟩
      · exact nomatch c
      · exact nomatch c
      · exact nomatch c
      · exact p1 y (Level.param.inj c).symm
  obtain ⟨d1, d2, d3⟩ := hd
  refine ⟨?_, fun _ => ⟨(r j).off, (r j).l, hR.w0, hR.w4, fun i x hx => ⟨(hR.el i x hx).1, d2 x (List.mem_of_getElem? hx)⟩, d3, ?_⟩⟩
  · have e8 := (LLA_toNat (j := j) (by omega)).2.2
    have w8 := hR.w8
    have b01 : bitL (A.lvls j) = 0 ∨ bitL (A.lvls j) = 1 := by unfold bitL; split; exact .inr rfl; exact .inl rfl
    rw [d1] at w8
    have w8 : ld32 C m (LLA j + 8) = some (bitL (A.lvls j)) := by rw [w8]; rcases b01 with e | e <;> rw [e] <;> rfl
    rw [ld32_eq C m (by omega)] at w8
    rw [ld8_eq]
    split at w8
    · rename_i hd
      rw [ite_eq_left hd]
      rw [ite_eq_left (by omega)] at w8
      have w8 := congrArg BitVec.toNat (Option.some.inj w8)
      unfold lo32 at w8; rw [BitVec.toNat_ofNat] at w8
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, show (LLA j + 8).toNat % 8 = 0 by omega, Nat.pow_zero, Nat.div_one]
      have : (bitL (A.lvls j)).toNat < 2 := by rcases b01 with e | e <;> rw [e] <;> decide
      omega
    · exact nomatch w8
  · have := hL.room j hj; omega

/-! ### The first half -/

/-- The bound of the bignums that nodes name (`nm_boundary` keeps those below it): it grows, to a number that is there. -/
def Kp (A : Atoms) (v v' : W) : Prop := v.toNat ≤ v'.toNat ∧ (v' = v ∨ ∃ x, x < 2 ^ 32 ∧ A.litR 3 x ∧ v' = nw x + 1)

theorem nw1_nat {x : Nat} (h : x < 2 ^ 32) : (nw x + 1).toNat = x + 1 := by
  rw [BitVec.toNat_add, nw_toNat h, show (1 : W).toNat = 1 from rfl]; omega

theorem Kp.same {A : Atoms} {v v' : W} (h : v' = v) : Kp A v v' := ⟨by rw [h]; exact Nat.le_refl _, .inl h⟩

theorem Kp.trans {A : Atoms} {v v' v'' : W} (h : Kp A v v') (h' : Kp A v' v'') : Kp A v v'' :=
  ⟨Nat.le_trans h.1 h'.1, h'.2.elim (fun e => by rw [e]; exact h.2) .inr⟩

/-- What the first half does. -/
structure PhS (C : Ctx) (A : Atoms) (env : Env) (B : Nat) (ps : Nat → List W) (n : Nat) (s s' : St σ) (ps' : Nat → List W) (n' P' : Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  fr : ∀ q, ¬ Ph1 q → s'.mem q = s.mem q
  le : n ≤ n'
  ext : ∀ j, j < n → ps' j = ps j
  st : NdE C s'.mem A env B ps' n' P'
  kp : Kp A (s.mem 68719478152) (s'.mem 68719478152)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {env : Env} {B : Nat} {ps ps' ps'' : Nat → List W} {n n' n'' P P' P'' : Nat} {s s' s'' : St σ}

theorem PhS.refl (h : NdE C s.mem A env B ps n P) : PhS C A env B ps n s s ps n P := ⟨.refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, h, .same rfl⟩

theorem PhS.trans (h : PhS C A env B ps n s s' ps' n' P') (h' : PhS C A env B ps' n' s' s'' ps'' n'' P'') : PhS C A env B ps n s s'' ps'' n'' P'' :=
  ⟨h.ffi.trans h'.ffi, fun q hq => (h'.fr q hq).trans (h.fr q hq), Nat.le_trans h.le h'.le, fun j hj => (h'.ext j (Nat.lt_of_lt_of_le hj h.le)).trans (h.ext j hj), h'.st, h.kp.trans h'.kp⟩

/-- The same memory with another clock. -/
theorem PhS.dec {c : Nat} (h : PhS C A env B ps n s ⟨s'.mem, c, s'.ffi⟩ ps' n' P') : PhS C A env B ps n s s' ps' n' P' := ⟨h.ffi, h.fr, h.le, h.ext, h.st, h.kp⟩

/-- A step of the sets. -/
theorem PhS.pv (hA : DomAll C) (hB : B ≤ 4026531840) (h : NdE C s.mem A env B ps n P) (h' : PvRes C s.mem A ps n P s s' ps' n' P') : PhS C A env B ps n s s' ps' n' P' := by
  refine ⟨h'.ffi, fun q hq => h'.fr q fun c => hq (.inl c), h'.nn, h'.ext, h.ph1 hA hB (fun q hq => h'.fr q fun c => hq (.inl c)) h'.st h'.nn h'.ext ?_, .same (h'.fr _ fun c => ?_)⟩
  · exact LitI_keep h.li fun q q1 q2 q3 => h'.fr q fun c => by
      rcases c with c | c
      · rcases c with (rfl | rfl | c | c) | c | c | rfl
        · revert q3; decide
        · revert q3; decide
        · omega
        · have := ownPS c; omega
        · unfold InArg at c; omega
        · omega
        · revert q3; decide
      · omega
  · have e : (68719478152 : W).toNat = 68719478152 := rfl
    rcases c with (c | c | c | c) | c
    · rcases c with c | c | c | c
      · revert c; decide
      · revert c; decide
      · omega
      · have := ownPS c; omega
    · unfold InArg at c; omega
    · omega
    · revert c; decide
    · omega

/-- A step of the flags of the literals and the mark of the bignums. -/
theorem PhS.cell (hA : DomAll C) (hB : B ≤ 4026531840) (h : NdE C s.mem A env B ps n P) (hf : SameF s.ffi s'.ffi) (e : ∀ q, ¬ (LitC q ∨ q = 68719478152) → s'.mem q = s.mem q) (hl : LitI s'.mem A env)
    (hkp : Kp A (s.mem 68719478152) (s'.mem 68719478152)) :
    PhS C A env B ps n s s' ps n P := by
  have na : ∀ q, PvOwn q ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) → ¬ (LitC q ∨ q = 68719478152) := fun q hq c => by
    have hc : q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478152 := by
      rcases c with (rfl | rfl | rfl) | rfl <;> decide
    rcases hq with (h | h) | h
    · rcases h with (h | h | h | h) | h | h | h
      · subst h; revert hc; decide
      · subst h; revert hc; decide
      · omega
      · have := ownPS h; omega
      · unfold InArg at h; omega
      · omega
      · subst h; revert hc; decide
    · omega
    · omega
  have col : ∀ q : W, q.toNat % 4 = 0 → 124554051584 ≤ q.toNat → q.toNat < 125896228864 → ld32 C s'.mem q = ld32 C s.mem q := fun q q4 q1 q2 => by
    have := align8_toNat q; exact ld32_congr q4 (e _ (na _ (.inl (.inr (by omega)))))
  refine ⟨hf, fun q hq => e q fun c => hq (.inr c), Nat.le_refl _, fun _ _ => rfl, h.ph1 hA hB (fun q hq => e q fun c => hq (.inr c)) ⟨?_, ?_, ?_, ?_, ?_⟩ (Nat.le_refl _) (fun _ _ => rfl) hl, hkp⟩
  · exact h.pv.sets.keep hA fun q hq => e q (na q (.inl (.inl (.inl hq))))
  · exact h.pv.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => e _ (na _ (.inl (.inl (ceA_puown hk).1)))
  · intro l hl v hv; have := LVM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.lv l hl v hv
  · intro l hl v hv; have := LSM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.ls l hl v hv
  · exact fun q q1 q2 => e q (na q (.inr ⟨q1, q2⟩))

/-- **What is read of a node.** -/
theorem NdE.kid (hA : DomAll C) {m : W → W} (h : NdE C m A env B ps n P) {N : W} {t : Expr} (hd : Den C m A B N t) : ∃ kt fl w M F i, ld8 C m (N + 12) = some (nw kt) ∧ kt ≤ 13 ∧ ld8 C m (N + 13) = some fl ∧
    ld32 C m (N + 12) = some w ∧ w >>> (16 : Nat) = nw (NM.rng t) ∧ MW C m N M F ∧ i < n ∧ ld32 C m (118648471552 + N >>> (2 : Nat)) = some (nw i) ∧ NVal A env (ps i) t fl (NM.rng t) M F := by
  obtain ⟨⟨fl, f1, f2⟩, ⟨w, w1, w2⟩, ⟨M, F, m1, m2⟩, ⟨i, i1, i2, i3⟩⟩ := h.all N t hd
  obtain ⟨k, _, _, _, r, hk, -⟩ := hd.view
  exact ⟨k, fl, w, M, F, i, r.tg, hk, f1, w1, w2, m1, i1, i2, ⟨f2, rfl, m2, i3⟩⟩

/-- The third field: the head of the spine for an application, else as given. -/
def Ch (C : Ctx) (m : W → W) (k : Nat) (a c c' : W) : Prop :=
  (k ≠ 4 → c' = c) ∧ (k = 4 → ∃ kt, ld8 C m (a + 12) = some kt ∧ (kt = 4 → ld32 C m (a + 8) = some c') ∧ (kt ≠ 4 → c' = a))

/-- **Between the two halves.** -/
def Cut (C : Ctx) (A : Atoms) (env : Env) (B : Nat) (ps : Nat → List W) (n : Nat) (s : St σ) (k : Nat) (a b c e : W) (t : Expr) (vs : List W) (s' : St σ) : Prop :=
  ∃ (Fr x0 M : W) (i r : Nat) (fl c' : W) (ps' : Nat → List W) (n' P' : Nat), vs = [Fr, x0, nw i, M, nw r, fl, nw B, nw k, a, b, c', e] ∧ i < n' ∧ r ≤ 2 ^ 32 ∧ c'.toNat < 2 ^ 32 ∧ Ch C s.mem k a c c' ∧
    PhS C A env B ps n s s' ps' n' P' ∧ (∀ M' F', ow M' = (ow M).clip (min r 65535) → Fcut M' F' Fr.toNat → NVal A env (ps' i) t fl (min r 65535) M' F') ∧
    (k = 9 → a.toNat < (s'.mem 68719478152).toNat)

theorem clip_bvar (i : Nat) : (NM.Mask.bvar i).clip (min (i + 1) 65535) = NM.Mask.bvar i := by
  unfold NM.Mask.bvar NM.Mask.clip
  by_cases h : i < 63
  · rw [ite_eq_left h, ite_eq_left (by omega), show min (i + 1) 65535 = i + 1 by omega]
    refine mask_ext ?_ rfl
    show 1 <<< i &&& (2 ^ (i + 1) - 1) = 1 <<< i
    have : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem clip_empty : NM.Mask.empty.clip 0 = NM.Mask.empty := mask_ext (by decide) (by decide)

theorem Fd_llps (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 108, 108, 95, 112, 115, 101, 116]) [a0] = Nm.l_fe_ll_pset C a0 := by
  unfold Fd; rw [Nm.F_fe_ll_pset h]; rfl

theorem NVal.zero {L : List W} {t : Expr} {f : W} (h : NVal A env L t f 0 0 4294967295) (Fr : Nat) : ∀ M' F', ow M' = (ow 0).clip (min 0 65535) → Fcut M' F' Fr → NVal A env L t f (min 0 65535) M' F' := fun M' F' e hF => by
  have e : ow M' = ow 0 := e.trans (by rw [ow_zero]; exact clip_empty)
  have o : ¬ 2 ^ 63 ≤ M'.toNat := fun q => by have := ow_ovf.2 q; rw [e, ow_zero] at this; exact nomatch this
  rw [hF.2 (by omega)]
  exact ⟨h.fl, h.rng, ⟨e.trans h.mask.1, h.mask.2⟩, h.par⟩

theorem PhS.low (h : PhS C A env B ps n s s' ps' n' P') : ∀ q : W, q.toNat < 2 ^ 36 → s'.mem q = s.mem q := fun q hq => h.fr q fun c => by have := c.num; omega

theorem PhS.den (h : PhS C A env B ps n s s' ps' n' P') {N : W} {t : Expr} (hd : Den C s.mem A B N t) : Den C s'.mem A B N t := hd.low h.low

theorem PhS.rd8 (h : PhS C A env B ps n s s' ps' n' P') {q : W} (hq : q.toNat < 2 ^ 36) : ld8 C s'.mem q = ld8 C s.mem q := ld8_congr (h.low _ (by have := align8_toNat q; omega))
theorem PhS.rd32 (h : PhS C A env B ps n s s' ps' n' P') {q : W} (h4 : q.toNat % 4 = 0) (hq : q.toNat < 2 ^ 36) : ld32 C s'.mem q = ld32 C s.mem q := ld32_congr h4 (h.low _ (by have := align8_toNat q; omega))

/-- The range under a binder. -/
theorem dn1_wp {m : W} {r : Nat} {R : List W} {Q : SR → St σ → Prop} (hr : r ≤ 65535) (h : Q (.norm (m :: nw (dr r) :: R)) s) :
    wp (if nw r = 0 then PM.pure (SR.norm (m :: nw r :: R)) else if nw r ≠ 65535 then PM.pure (SR.norm (m :: (nw r - 1) :: R)) else PM.pure (SR.norm (m :: nw r :: R))) Q X s := by
  refine wp_ite (fun g => wp_pure ?_) fun g => wp_ite (fun g2 => wp_pure ?_) fun g2 => wp_pure ?_
  · obtain rfl : r = 0 := nw_inj (by omega) (by decide) g
    exact h
  · have h0 : r ≠ 0 := fun c => g (by rw [c]; rfl)
    have h1 : r ≠ 65535 := fun c => g2 (by rw [c]; rfl)
    have : nw r - 1 = nw (dr r) := BitVec.eq_of_toNat_eq (by
      unfold dr; rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
    rw [this]; exact h
  · obtain rfl : r = 65535 := nw_inj (by omega) (by decide) (Decidable.byContradiction g2)
    exact h

/-- The mask and the bound under a binder. -/
theorem dn0_wp {m a b c d F : W} {R : List W} {Q : SR → St σ → Prop} (hn : (m.toNat < 2 ^ 63 → F = 4294967295) ∧ 63 ≤ F.toNat ∧ F.toNat ≤ 4294967295)
    (h : ∀ m' F', Cm m' F' ((ow m).down F.toNat, (ow m).fdown F.toNat) → Q (.norm (m' :: a :: b :: c :: d :: F' :: R)) s) :
    wp (if 9223372036854775808 ≤ m then PM.pure (SR.norm (((m &&& 9223372036854775807) >>> (1 : Nat) ||| (9223372036854775808 : W) ||| (if F = 63 then (1 : W) else 0) <<< (62 : Nat)) :: a :: b :: c :: d :: (F - if F ≠ 63 then 1 else 0) :: R))
      else PM.pure (SR.norm (m >>> (1 : Nat) :: a :: b :: c :: d :: F :: R))) Q X s := by
  refine wp_ite (fun g => wp_pure (h (shM m F) (shF F) (Cm.down2 ?_ hn.2.1))) fun g => wp_pure (?_) <;> rw [BitVec.le_def, show (9223372036854775808 : W).toNat = 2 ^ 63 by decide] at g
  · exact g
  · have := Cm.down1 (F := F) (Nat.lt_of_not_le g)
    exact h _ _ (by rw [← hn.1 (Nat.lt_of_not_le g)] at this; exact this)

theorem nw_max {a b : Nat} (ha : a ≤ 65535) (hb : b ≤ 65535) : nw (max a b) = if nw a < nw b then nw b else nw a := by
  by_cases h : a < b
  · rw [ite_eq_left (by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]; exact h), Nat.max_eq_right (Nat.le_of_lt h)]
  · rw [ite_eq_right (by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]; exact h), Nat.max_eq_left (Nat.le_of_not_lt h)]

theorem dr_le {r : Nat} (h : r ≤ 65535) : dr r ≤ 65535 := by unfold dr; omega

/-- A union, as a step of the state. -/
theorem PhS.pun (hA : DomAll C) (hB : B ≤ 4026531840) (h : NdE C s.mem A env B ps n P) {s1 : St σ} {c : Nat} (m1 : s1.mem = s.mem) (f1 : s1.ffi = s.ffi) (h' : PuRes C ps n P ⟨s1.mem, c, s1.ffi⟩ s' ps' n' P') :
    PhS C A env B ps n s s' ps' n' P' :=
  PhS.pv hA hB h (PuRes.pv (m0 := s.mem) ⟨by rw [← f1]; exact h'.ffi, fun q hq => (h'.fr q hq).trans (by show s1.mem q = _; rw [m1]), h'.nn, h'.pp, h'.ext, h'.sets, h'.pun⟩ h.pv)

theorem popQ_norm {f : List W → List W} {Q : SR → St σ → Prop} {vs : List W} (h : Q (.norm (f vs)) s) : popQ f Q (.norm vs) s := h
theorem seqQ_norm {k : List W → PM σ SR} {Q : SR → St σ → Prop} {vs : List W} (h : wp (k vs) Q X s) : seqQ k Q X (.norm vs) s := h

/-- The steps that a tag does not take. -/
macro "skps" : tactic => `(tactic| repeat (refine seq_norm ?_; try nrm))

/-- The terms with two parts or more. -/
theorem view_bin {D : W → Expr → Prop} {N a b c : W} {k : Nat} {t : Expr} (hv : View A D N a b c k t) (hk : 4 ≤ k ∧ k ≤ 7) : ∃ F E, D a F ∧ D b E ∧
    ((k = 4 ∧ t = .app F E) ∨ (k = 5 ∧ t = .lam F E) ∨ (k = 6 ∧ t = .forallE F E) ∨ (k = 7 ∧ ∃ V, D c V ∧ t = .letE F E V)) := by
  cases hv with
  | app h1 h2 h3 h4 => exact ⟨_, _, h3, h4, .inl ⟨rfl, rfl⟩⟩
  | lam h1 h2 h3 h4 => exact ⟨_, _, h3, h4, .inr (.inl ⟨rfl, rfl⟩)⟩
  | pi h1 h2 h3 h4 => exact ⟨_, _, h3, h4, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  | letE h1 h2 h3 h4 h5 h6 => exact ⟨_, _, h4, h5, .inr (.inr (.inr ⟨rfl, _, h6, rfl⟩))⟩
  | lit e1 e2 h1 h2 h3 h4 => omega
  | _ => omega

/-- **After `nd_new`**: the node `B` is the term `t`. -/
structure NdPost (C : Ctx) (A : Atoms) (env : Env) (B : Nat) (ps : Nat → List W) (n : Nat) (k : Nat) (a b c : W) (t : Expr) (s : St σ) (w : W) (s' : St σ) : Prop where
  w : w = nw B
  ffi : SameF s.ffi s'.ffi
  fr : ∀ q, ¬ Ph1 q → ¬ Ph2 B q → s'.mem q = s.mem q
  kp : Kp A (s.mem 68719478152) (s'.mem 68719478152) ∧ (k = 9 → a.toNat < (s'.mem 68719478152).toNat)
  ex : ∃ ps' n' P' c', n ≤ n' ∧ (∀ j, j < n → ps' j = ps j) ∧ NdE C s'.mem A env (B + 16) ps' n' P' ∧ Den C s'.mem A (B + 16) (nw B) t ∧ Row C s'.mem (B + 16) (nw B) k a b c' ∧ Ch C s.mem k a c c'

theorem view_12 {D : W → Expr → Prop} {N a b c : W} {t : Expr} (hv : View A D N a b c 12 t) : ∃ E, D b E := by
  generalize hk : 12 = k at hv
  cases hv with
  | proj e1 e2 h1 h2 h3 h4 => exact ⟨_, h4⟩
  | lit e1 e2 h1 h2 h3 h4 => omega
  | _ => omega

theorem view_fv {D : W → Expr → Prop} {N a b c : W} {k : Nat} {t : Expr} (hv : View A D N a b c k t) (h : t.hasFvar = true) : k = 13 ∨ k = 12 ∨ (4 ≤ k ∧ k ≤ 7) := by
  cases hv with
  | bvar _ _ => exact nomatch h
  | sort _ _ _ => exact nomatch h
  | const _ _ _ _ _ => exact nomatch h
  | lit _ _ _ _ _ _ => exact nomatch h
  | _ => omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **`nd_new`.** -/
theorem nd_new_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hK : LitK A) (hf : DropOk s.ffi relName) (h : NdE C s.mem A env B ps n P) (hB : B < 4026531840) (hB16 : B % 16 = 0)
    {k : Nat} {a b c e : W} {t : Expr} (hv : View A (Den C s.mem A B) (nw B) a b c k t) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32)
    (hls : k = 3 → ∀ j, j < 2 ^ 32 → b = nw j → LvL A j) :
    wp (Nm.l_nd_new C (nw k) a b c e) (NdPost C A env B ps n k a b c t s) X s := by
  have hB' : B ≤ 4026531840 := Nat.le_of_lt hB
  have hlo := h.lo
  obtain ⟨hs0, hs1⟩ := Reps_ls0 h.rp
  have hcp := h.pv.sets.cap; have hps := h.pv.sets.pos
  have hNB : (nw B).toNat = B := nw_toNat (by omega)
  dsimp only [Nm.l_nd_new, Nm.s_nd_new]
  refine wp_ev (a := nw B) (by show ld64 C s.mem _ = _; rw [ld64_dom (hA _ (by decide) (by decide) (by decide)), h.cnt]) (wp_retS ?_)
  iterate 7 rw [seqS_assoc]
  refine wp_seqI (Cut C A env B ps n s k a b c e t) ?_ ?_
  · iterate 6 rw [← seqS_assoc]
    by_cases hk : 4 ≤ k ∧ k ≤ 7
    · -- two parts or more
      obtain ⟨F, E, hF, hE, hw⟩ := view_bin hv hk
      have k4 : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      obtain ⟨ka, fa, wa, Ma, Fa, ia, a1, ak, a2, a3, a4, a5, a6, a7, va⟩ := h.kid hA hF
      obtain ⟨kb, fb, wb, Mb, Fb, ib, b1, bk, b2, b3, b4, b5, b6, b7, vb⟩ := h.kid hA hE
      have ra := NM.rng_le F; have rb := NM.rng_le E
      obtain ⟨_, _, _, a9, rowa, -⟩ := hF.view
      have hpa := rowa.hi; have hpl := rowa.lo; have hp16 := rowa.al
      try nrm
      iterate 7 (refine wp_seqS (wp_skip (by rcases k4 with rfl | rfl | rfl | rfl <;> decide) ?_); show wp _ _ _ _; try nrm)
      refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun g => absurd (show nw k ≤ 7 by rcases k4 with rfl | rfl | rfl | rfl <;> decide) g) fun g => absurd (show 4 ≤ nw k by rcases k4 with rfl | rfl | rfl | rfl <;> decide) g
      refine wp_ev (a := fa) (by exact a2) (wp_ev (a := fb) (by exact b2) (wp_ev (a := wa) (by exact a3) (wp_ev (a := wb) (by exact b3) (wp_popS (wp_call ((nd_mask_wp (M := Mb) (by exact b5.at hA h.wm)).imp ?_ fun _ _ _ x => wp_throw x))))))
      rintro _ s0 ⟨e3, m0, f0⟩
      have e3 := e3.symm; subst e3
      have m0 : s0.mem = s.mem := m0
      have f0 : s0.ffi = s.ffi := f0
      refine wp_popS (wp_seqS (wp_call ((nd_far_wp (s := s0.dec) (M := Mb) (F := Fb) (by show WmN s0.mem; rw [m0]; exact h.wm) (by show MW C s0.mem _ _ _; rw [m0]; exact b5)).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro _ s1 ⟨e3, m1, f1⟩
      have e3 := e3.symm; subst e3
      have m1 : s1.mem = s.mem := Eq.trans m1 m0
      have f1 : s1.ffi = s.ffi := Eq.trans f1 f0
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      refine wp_ev (a := nw ia) (by show ld32 C s1.mem _ = _; rw [m1]; exact a7) (wp_ev (a := nw ib) (by show ld32 C s1.mem _ = _; rw [m1]; exact b7) (wp_seqS ?_))
      refine wp_call ((pun_wp (s := s1.dec) hA hX (by show DropOk s1.ffi _; rw [f1]; exact hf) (by show PsC C s1.mem _ _ _; rw [m1]; exact h.pv.sets) (by show PunC s1.mem _ _; rw [m1]; exact h.pv.pun) a6 b6).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨r2, ps2, n2, P2, rfl, j2, R2, u1, u2⟩
      have S2 : PhS C A env B ps n s s2 ps2 n2 P2 := PhS.pun hA hB' h m1 f1 R2
      rw [a4, b4]
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      -- the second part, seen from outside
      refine wp_seqI (fun vs s3 => ∃ (Mb' Fb' fb' c' : W) (rb' r' : Nat) (ps3 : Nat → List W) (n3 P3 : Nat), vs = [Mb', nw rb', nw (NM.rng F), fb', fa, Fb', 0, nw r', 0, 0, 0, nw B, nw k, a, b, c', e] ∧ rb' ≤ 65535 ∧ r' < n3 ∧ c'.toNat < 2 ^ 32 ∧
        Ch C s.mem k a c c' ∧ PhS C A env B ps n s s3 ps3 n3 P3 ∧ ∀ M1 F1, NVal A env (ps ia) F fa (NM.rng F) M1 F1 → ∀ M' F', ow M' = (ow (M1 ||| Mb')).clip (max (NM.rng F) rb') → Fcut M' F' (min F1.toNat Fb'.toNat) →
          NVal A env (ps3 r') t (((fa ||| fb') &&& 5) ||| (fa &&& fb' &&& 2)) (max (NM.rng F) rb') M' F') ?_ ?_
      · rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, V, hV, rfl⟩
        · -- an application: the head of the spine
          have q12 := (node_ad hpa) 12 (by decide); rw [show (12 : W).toNat = 12 from rfl] at q12
          have q8 := (node_ad hpa) 8 (by decide); rw [show (8 : W).toNat = 8 from rfl] at q8
          nrm
          refine wp_ev (a := nw ka) (by show ld8 C s2.mem _ = _; rw [S2.rd8 (by omega)]; exact a1) (wp_ite (fun g => ?_) fun g => ?_)
          · refine wp_ev (a := a9) (by show ld32 C s2.mem _ = _; rw [S2.rd32 (by omega) (by omega)]; exact rowa.c) (wp_pure ?_)
            exact ⟨Mb, Fb, fb, a9, NM.rng E, r2, ps2, n2, P2, rfl, rb, j2, ld32_lt (by omega) rowa.c, ⟨fun q => absurd rfl q, fun _ => ⟨_, a1, fun _ => rowa.c, fun q => absurd g q⟩⟩, S2, fun M1 F1 v1 M' F' hM hF => v1.app vb u1 u2 hM hF⟩
          · refine wp_pure ?_
            exact ⟨Mb, Fb, fb, a, NM.rng E, r2, ps2, n2, P2, rfl, rb, j2, ha, ⟨fun q => absurd rfl q, fun _ => ⟨_, a1, fun q => absurd q g, fun _ => rfl⟩⟩, S2, fun M1 F1 v1 M' F' hM hF => v1.app vb u1 u2 hM hF⟩
        · nrm
          refine wp_seqS (dn1_wp rb ?_)
          show wp _ _ _ _
          nrm
          refine dn0_wp vb.mask.no fun m' F' hm' => ?_
          exact ⟨m', F', fb, c, dr (NM.rng E), r2, ps2, n2, P2, rfl, dr_le rb, j2, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩, S2, fun M1 F1 v1 M' F' hM hF => v1.lam vb u1 u2 hm' hM hF⟩
        · nrm
          refine wp_seqS (dn1_wp rb ?_)
          show wp _ _ _ _
          nrm
          refine dn0_wp vb.mask.no fun m' F' hm' => ?_
          exact ⟨m', F', fb, c, dr (NM.rng E), r2, ps2, n2, P2, rfl, dr_le rb, j2, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩, S2, fun M1 F1 v1 M' F' hM hF => v1.pi vb u1 u2 hm' hM hF⟩
        · -- a `let`: a third part
          obtain ⟨kc, fc, wc, Mc, Fc, ic, c1, ck, c2, c3, c4, c5, c6, c7, vc⟩ := S2.st.kid hA (S2.den hV)
          have rc := NM.rng_le V
          nrm
          refine wp_ev (a := fc) (by exact c2) (wp_ev (a := wc) (by exact c3) (wp_popS (wp_call ((nd_mask_wp (M := Mc) (by exact c5.at hA S2.st.wm)).imp ?_ fun _ _ _ x => wp_throw x))))
          rintro _ s3 ⟨e3, m3, f3⟩
          have e3 := e3.symm; subst e3
          have m3 : s3.mem = s2.mem := m3
          have f3 : s3.ffi = s2.ffi := f3
          refine wp_ev (a := nw ic) (by show ld32 C s3.mem _ = _; rw [m3]; exact c7) (wp_popS (wp_seqS ?_))
          refine wp_call ((pun_wp (s := s3.dec) hA hX (by show DropOk s3.ffi _; rw [f3]; exact hf.same S2.ffi) (by show PsC C s3.mem _ _ _; rw [m3]; exact S2.st.pv.sets) (by show PunC s3.mem _ _; rw [m3]; exact S2.st.pv.pun) j2 c6).imp ?_ fun _ _ _ x => wp_throw x)
          rintro w s4 ⟨r4, ps4, n4, P4, rfl, j4, R4, u3, u4⟩
          have S4 : PhS C A env B ps n s s4 ps4 n4 P4 := S2.trans (PhS.pun hA hB' S2.st m3 f3 R4)
          rw [c4]
          refine wp_pure ?_
          show wp _ _ _ _
          nrm
          refine wp_seqS (dn1_wp rc ?_)
          show wp _ _ _ _
          nrm
          refine wp_seqI (fun vs s4' => ∃ m' F3' F', vs = [m', nw (dr (NM.rng V)), fc, Mb, nw (NM.rng E), nw (NM.rng F), fb, fa, F', 0, nw r4, 0, 0, 0, nw B, nw 7, a, b, c, e] ∧ Still s4 s4' ∧
            Cm m' F3' ((ow Mc).down Fc.toNat, (ow Mc).fdown Fc.toNat) ∧ F'.toNat = min Fb.toNat F3'.toNat) ?_ ?_
          · have nb := vb.mask.no
            have nc := vc.mask.no
            refine wp_ite (fun g => ?_) fun g => ?_ <;> rw [BitVec.le_def, show (9223372036854775808 : W).toNat = 2 ^ 63 by decide] at g
            · refine wp_call ((nd_far_wp (s := s4.dec) (M := Mc) (F := Fc) S4.st.wm ?_).imp ?_ fun _ _ _ x => wp_throw x)
              · have := (S4.st.kid hA (S4.den hV))
                obtain ⟨_, _, _, Mx, Fx, _, -, -, -, -, -, y1, -, -, y2⟩ := this
                have e1 : Fx = Fc := BitVec.eq_of_toNat_eq (y2.mask.2.trans vc.mask.2.symm)
                have e2 : ow Mx = ow Mc := y2.mask.1.trans vc.mask.1.symm
                have e3 : Mx = Mc := ow_inj e2
                rw [e1, e3] at y1; exact y1
              rintro _ s5 ⟨e3, m5, f5⟩
              have e3 := e3.symm; subst e3
              refine wp_ite (fun g2 => wp_pure ⟨shM Mc Fc, shF Fc, shF Fc, rfl, ⟨m5, f5⟩, Cm.down2 g nc.2.1, ?_⟩) fun g2 => wp_pure ⟨shM Mc Fc, shF Fc, Fb, rfl, ⟨m5, f5⟩, Cm.down2 g nc.2.1, ?_⟩ <;>
                (have g2' := g2; rw [BitVec.lt_def] at g2'; unfold shF; omega)
            · refine wp_pure ⟨_, 4294967295, Fb, rfl, ⟨rfl, rfl⟩, Cm.down1 (Nat.lt_of_not_le g), ?_⟩
              rw [show (4294967295 : W).toNat = 4294967295 from rfl]; omega
          rintro vs s4' ⟨m', F3', F', rfl, ⟨m4', f4'⟩, hm', hF'⟩
          nrm
          refine wp_seqI (fun vs s5 => vs = [m', nw (dr (NM.rng V)), fc, Mb, nw (max (NM.rng E) (dr (NM.rng V))), nw (NM.rng F), ((fb ||| fc) &&& 5) ||| (fb &&& fc &&& 2), fa, F', 0, nw r4, 0, 0, 0, nw B, nw 7, a, b, c, e] ∧ Still s4 s5) ?_ ?_
          · refine wp_ite (fun g => wp_pure ⟨?_, m4', f4'⟩) fun g => wp_pure ⟨?_, m4', f4'⟩
            · rw [nw_max rb (dr_le rc), ite_eq_left g]; rfl
            · rw [nw_max rb (dr_le rc), ite_eq_right g]; rfl
          rintro vs s5 ⟨rfl, m5, f5⟩
          nrm
          refine wp_pure ?_
          exact ⟨Mb ||| m', F', _, c, max (NM.rng E) (dr (NM.rng V)), r4, ps4, n4, P4, rfl, by have := dr_le rc; omega, j4, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩,
            ⟨by rw [f5]; exact S4.ffi, by rw [m5]; exact S4.fr, S4.le, S4.ext, by rw [m5]; exact S4.st, by rw [m5]; exact S4.kp⟩, fun M1 F1 v1 M' F'' hM hF => v1.letE vb vc (fun x hx => u3 x (u1 x hx)) (fun x hx => u3 x (u2 x hx)) u4 hm' hM (by rw [← hF']; exact hF)⟩
      rintro vs s3 ⟨Mb', Fb', fb', c', rb', r', ps3, n3, P3, rfl, hrb, j3, hc', hch, S3, hval⟩
      nrm
      refine wp_seqI (fun vs s4 => vs = [Mb', nw rb', nw (NM.rng F), fb', fa, Fb', 0, nw r', 0, nw (max (NM.rng F) rb'), ((fa ||| fb') &&& 5) ||| (fa &&& fb' &&& 2), nw B, nw k, a, b, c', e] ∧ Still s3 s4) ?_ ?_
      · refine wp_ite (fun g => wp_pure ⟨?_, rfl, rfl⟩) fun g => wp_pure ⟨?_, rfl, rfl⟩
        · rw [nw_max ra hrb, ite_eq_left g]; rfl
        · rw [nw_max ra hrb, ite_eq_right g]; rfl
      rintro vs s4 ⟨rfl, m4, f4⟩
      nrm
      obtain ⟨kt, fl', w', Ma', Fa', i', -, -, -, -, -, d5, -, -, vd⟩ := S3.st.kid hA (S3.den hF)
      refine wp_call ((nd_mask_wp (M := Ma') (by show MaskAt C s4.mem _ _; rw [m4]; exact d5.at hA S3.st.wm)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s5 ⟨e3, m5, f5⟩
      have e3 := e3.symm; subst e3
      have m5 : s5.mem = s3.mem := Eq.trans m5 m4
      have f5 : s5.ffi = s3.ffi := Eq.trans f5 f4
      refine wp_popS (wp_call ((nd_far_wp (s := s5.dec) (M := Ma') (F := Fa') (by show WmN s5.mem; rw [m5]; exact S3.st.wm) (by show MW C s5.mem _ _ _; rw [m5]; exact d5)).imp ?_ fun _ _ _ x => wp_throw x))
      rintro _ s6 ⟨e3, m6, f6⟩
      have e3 := e3.symm; subst e3
      have m5 : s6.mem = s3.mem := Eq.trans m6 m5
      have f5 : s6.ffi = s3.ffi := Eq.trans f6 f5
      suffices H : ∀ Fr : W, Fr.toNat = min Fa'.toNat Fb'.toNat → Cut C A env B ps n s k a b c e t [Fr, 0, nw r', Ma' ||| Mb', nw (max (NM.rng F) rb'), ((fa ||| fb') &&& 5) ||| (fa &&& fb' &&& 2), nw B, nw k, a, b, c', e] s6 by
        refine wp_ite (fun g => wp_pure (H Fa' ?_)) fun g => wp_pure (H Fb' ?_) <;> (rw [BitVec.lt_def] at g; omega)
      intro Fr hFr
      refine ⟨Fr, 0, Ma' ||| Mb', r', max (NM.rng F) rb', _, c', ps3, n3, P3, rfl, j3, by omega, hc', hch, ⟨by rw [f5]; exact S3.ffi, by rw [m5]; exact S3.fr, S3.le, S3.ext, by rw [m5]; exact S3.st, by rw [m5]; exact S3.kp⟩, fun M' F' hM hF => ?_, fun q => by omega⟩
      rw [Nat.min_eq_left (by omega)] at hM ⊢
      exact hval Ma' Fa' ⟨va.fl, va.rng, vd.mask, va.par⟩ M' F' hM (by rw [← hFr]; exact hF)
    cases hv with
    | app _ _ _ _ => exact absurd ⟨by decide, by decide⟩ hk
    | lam _ _ _ _ => exact absurd ⟨by decide, by decide⟩ hk
    | pi _ _ _ _ => exact absurd ⟨by decide, by decide⟩ hk
    | letE _ _ _ _ _ _ => exact absurd ⟨by decide, by decide⟩ hk
    | @bvar j e1 h1 =>
      subst e1
      have e2 : nw j + 1 = nw (j + 1) := nw_succ h1
      have fin : ∀ M0 F0, ow M0 = NM.Mask.bvar j → F0.toNat = (if j < 63 then NM.Mask.nofar else min j 4294967294) → Cut C A env B ps n s 1 (nw j) b c e (.bvar j) [F0, 0, 0, M0, nw j + 1, 2, nw B, nw 1, nw j, b, c, e] s := fun M0 F0 h0 hF0 =>
        ⟨F0, 0, M0, 0, j + 1, 2, c, ps, n, P, by rw [e2]; rfl, hps, h1, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩, .refl h, fun M' F' hM hF => NVal.bvar (by rw [hM, h0, clip_bvar]) (by
          have e : ow M' = NM.Mask.bvar j := by rw [hM, h0, clip_bvar]
          by_cases q : 2 ^ 63 ≤ M'.toNat
          · rw [hF.1 q, hF0]
          · have o : (NM.Mask.bvar j).ovf = false := by rw [← e]; exact decide_eq_false q
            have : j < 63 := Decidable.byContradiction fun c => by unfold NM.Mask.bvar at o; rw [ite_eq_right c] at o; exact nomatch o
            rw [hF.2 (by omega), ite_eq_left this]; rfl), fun q => absurd q (by decide)⟩
      nrm
      refine wp_seqS (wp_ite (fun g => wp_ite (fun _ => wp_pure ?_) fun g2 => ?_) fun g => wp_ite (fun g2 => wp_pure ?_) fun g2 => wp_pure ?_)
      · rw [BitVec.lt_def, nw_toNat h1, show (63 : W).toNat = 63 from rfl] at g
        show wp _ _ _ _
        nrm; skps
        exact wp_pure (fin _ _ (by rw [nw_toNat h1]; exact ow_bvar1 g) (by rw [ite_eq_left g]; rfl))
      · rw [BitVec.lt_def, nw_toNat h1, show (63 : W).toNat = 63 from rfl] at g
        rw [nw_toNat h1] at g2; omega
      · rw [BitVec.lt_def, nw_toNat h1, show (63 : W).toNat = 63 from rfl] at g
        rw [BitVec.lt_def, nw_toNat h1, show (4294967294 : W).toNat = 4294967294 from rfl] at g2
        show wp _ _ _ _
        nrm; skps
        exact wp_pure (fin _ _ (ow_bvar2 g) (by rw [ite_eq_right g, show (4294967294 : W).toNat = 4294967294 from rfl]; omega))
      · rw [BitVec.lt_def, nw_toNat h1, show (63 : W).toNat = 63 from rfl] at g
        rw [BitVec.lt_def, nw_toNat h1, show (4294967294 : W).toNat = 4294967294 from rfl] at g2
        show wp _ _ _ _
        nrm; skps
        exact wp_pure (fin _ _ (ow_bvar2 g) (by rw [ite_eq_right g, nw_toNat h1]; omega))
    | @sort l e1 h1 h2 =>
      subst e1
      nrm; skps
      rw [Fd_lvps hctx]
      refine wp_seqS (wp_seqS (wp_call ((lv_pset_wp (m0 := s.mem) hctx hA hX h.rp.lv l _ ps n P (by exact hf) (by exact h.pv) h2).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro w s1 ⟨r, ps1, n1, P1, rfl, k1, R1, i1⟩
      have S1 : PhS C A env B ps n s s1 ps1 n1 P1 := PhS.pv hA hB' h ⟨R1.ffi, R1.fr, R1.nn, R1.pp, R1.ext, R1.st⟩
      obtain ⟨fl, f1, -, f3, -⟩ := S1.st.rp.lv.flags h2
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      refine wp_ev (a := fl) (by exact f1) (wp_pure ?_)
      show wp _ _ _ _
      nrm; skps
      exact wp_pure ⟨4294967295, 0, 0, r, 0, 2 ||| fl &&& 1, c, ps1, n1, P1, rfl, k1, by decide, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩, S1, (NVal.sort (i1 _ (List.mem_singleton_self _)) f3).zero _, fun q => absurd q (by decide)⟩
    | @const j l e1 e2 h1 h2 h3 =>
      subst e1 e2
      have hl := hls rfl l h2 rfl
      nrm; skps
      rw [Fd_llps hctx]
      refine wp_seqS (wp_seqS (wp_call ((ll_pset_wp (m0 := s.mem) hctx hA hX h.rp.lv (by exact hf) (by exact h.pv) h3 hs0 hs1 (Reps_lsAt h.rp h3 hl).2).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro w s1 ⟨r, ps1, n1, P1, rfl, k1, R1, i1⟩
      have S1 : PhS C A env B ps n s s1 ps1 n1 P1 := PhS.pv hA hB' h ⟨R1.ffi, R1.fr, R1.nn, R1.pp, R1.ext, R1.st⟩
      have f1 := (Reps_lsAt S1.st.rp h3 hl).1
      obtain ⟨w, kk, g1, g2, g3, -⟩ := S1.st.kd j h1
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have fin : ∀ (o : Bool) (fl : W) (s2 : St σ), Still s1 s2 → (o = true → kk ≠ 0) → fl = flw ((A.lvls l).any Level.hasParam) o false → Cut C A env B ps n s 3 (nw j) (nw l) c e (.const (A.name j) (A.lvls l)) [4294967295, 0, nw r, 0, 0, fl, nw B, nw 3, nw j, nw l, c, e] s2 :=
        fun o fl s2 ⟨m2, f2⟩ ho hfl => ⟨4294967295, 0, 0, r, 0, fl, c, ps1, n1, P1, rfl, k1, by decide, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩,
          ⟨by rw [f2]; exact S1.ffi, by rw [m2]; exact S1.fr, S1.le, S1.ext, by rw [m2]; exact S1.st, by rw [m2]; exact S1.kp⟩, by rw [hfl]; exact (NVal.const i1 fun q => g3.1 (ho q)).zero _, fun q => absurd q (by decide)⟩
      refine wp_ev (a := bitL (A.lvls l)) (by exact f1) (wp_ev (a := w) (by exact g1) (wp_ev (a := kk) (by exact g2) (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_))) <;> refine (show wp _ _ _ _ from ?_) <;> nrm <;> skps
      · exact wp_pure (fin false _ _ ⟨rfl, rfl⟩ (fun c => nomatch c) (by unfold bitL; cases (A.lvls l).any Level.hasParam <;> decide))
      · exact wp_pure (fin true _ _ ⟨rfl, rfl⟩ (fun _ => q) (by unfold bitL; cases (A.lvls l).any Level.hasParam <;> decide))
    | @fvar j T e1 h1 h2 h3 =>
      subst e1
      obtain ⟨kt, fl, w, M, F, i, -, -, f1, -, -, -, p1, p2, hv⟩ := h.kid hA h3
      nrm; skps
      refine wp_seqS (wp_ev (a := fl) (by exact f1) (wp_ev (a := nw i) (by exact p2) (wp_pure ?_)))
      show wp _ _ _ _
      nrm; skps
      exact wp_pure ⟨4294967295, nw j + 1, 0, i, 0, fl &&& (1 ||| 2) ||| 4, c, ps, n, P, rfl, p1, by decide, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩, .refl h, (NVal.fvar hv).zero _, fun q => absurd q (by decide)⟩
    | @proj j i0 E e1 e2 h1 h2 h3 h4 =>
      subst e1 e2
      obtain ⟨kt, fl, w, M, F, i, -, -, f1, w1, w2, hM, p1, p2, hv⟩ := h.kid hA h4
      obtain ⟨w', kk, g1, g2, g3, -⟩ := h.kd j h1
      nrm; skps
      refine wp_seqS (wp_ev (a := fl) (by exact f1) (wp_ev (a := fl) (by exact f1) (wp_seqI (fun vs s1 => ∃ o : Bool, vs = [4294967295, 0, 0, 0, 0, (fl &&& 5) ||| (if o then 2 else 0), nw B, nw 12, nw j, b, nw i0, e] ∧ Still s s1 ∧
        (o = true → fl &&& 2 ≠ 0 ∧ kk ≠ 0)) ?_ ?_)))
      · refine wp_ite (fun q => wp_pure ⟨false, ?_, ⟨rfl, rfl⟩, fun c => nomatch c⟩) fun q => wp_ev (a := w') (by exact g1) (wp_ev (a := kk) (by exact g2) (wp_ite (fun q2 => wp_pure ⟨false, ?_, ⟨rfl, rfl⟩, fun c => nomatch c⟩)
          fun q2 => wp_pure ⟨true, rfl, ⟨rfl, rfl⟩, fun _ => ⟨q, q2⟩⟩))
        · show _ = [4294967295, 0, 0, 0, 0, (fl &&& 5) ||| 0, nw B, nw 12, nw j, b, nw i0, e]; rw [show (fl &&& 5) ||| (0 : W) = fl &&& 5 from BitVec.or_zero]; rfl
        · show _ = [4294967295, 0, 0, 0, 0, (fl &&& 5) ||| 0, nw B, nw 12, nw j, b, nw i0, e]; rw [show (fl &&& 5) ||| (0 : W) = fl &&& 5 from BitVec.or_zero]; rfl
      rintro vs s1 ⟨o, rfl, ⟨m1, q1⟩, ho⟩
      nrm
      refine wp_ev (a := w) (by show ld32 C s1.mem _ = _; rw [m1]; exact w1) (wp_seqS (wp_call ((nd_mask_wp (M := M) (by show MaskAt C s1.mem _ _; rw [m1]; exact hM.at hA h.wm)).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro _ s0 ⟨e3, m0, q0⟩
      have e3 := e3.symm; subst e3
      have m0 : s0.mem = s.mem := m0.trans m1
      have q0 : s0.ffi = s.ffi := q0.trans q1
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      refine wp_seqS (wp_call ((nd_far_wp (s := s0.dec) (M := M) (F := F) (by show WmN s0.mem; rw [m0]; exact h.wm) (by show MW C s0.mem _ _ _; rw [m0]; exact hM)).imp ?_ fun _ _ _ x => wp_throw x))
      rintro _ s2 ⟨e3, m2, q2⟩
      have e3 := e3.symm; subst e3
      have m2 : s2.mem = s.mem := m2.trans m0
      have q2 : s2.ffi = s.ffi := q2.trans q0
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      refine wp_ev (a := nw i) (by show ld32 C s2.mem _ = _; rw [m2]; exact p2) (wp_pure ?_)
      show wp _ _ _ _
      nrm; skps
      have hr := NM.rng_le E
      rw [w2]
      refine wp_pure ⟨F, 0, M, i, NM.rng E, _, nw i0, ps, n, P, rfl, p1, by omega, hc, ⟨fun _ => rfl, fun q => absurd q (by decide)⟩, ⟨by show SameF s.ffi s2.ffi; rw [q2]; exact .refl _, fun q _ => by show s2.mem q = _; rw [m2], Nat.le_refl _, fun _ _ => rfl, by show NdE C s2.mem _ _ _ _ _ _; rw [m2]; exact h, .same (by show s2.mem _ = _; rw [m2])⟩, fun M' F' e hF => ?_, fun q => absurd q (by decide)⟩
      rw [Nat.min_eq_left hr] at e ⊢
      exact hv.proj (fun q => ⟨(ho q).1, g3.1 (ho q).2⟩) e hF
    | @lit _ j x e1 e2 h1 h2 h3 h4 =>
      subst e1 e2
      obtain ⟨l1, l2, l3⟩ := hK j x h4
      have ek : ∀ {m m' : W → W}, (∀ q, ¬ LitC q → m' q = m q) → m' 68719478152 = m 68719478152 := fun e => e _ fun c => by rcases c with c | c | c <;> revert c <;> decide
      have lt : ∀ {q : W} {s1 : St σ}, PhS C A env B ps n s s1 ps n P → (litNeed env q = true → Expr.constsResolve env (.lit (A.lit j x)) = true) → ∀ {k' : W → PM σ SR} {Q : SR → St σ → Prop},
          (∀ w s2, PhS C A env B ps n s s2 ps n P → (w ≠ 0 → Expr.constsResolve env (.lit (A.lit j x)) = true) → s2.mem 68719478152 = s1.mem 68719478152 → wp (k' w) Q X s2) → wp (PM.call (Nm.l_fe_lits C q) k' PM.throw) Q X s1 := fun {q s1} S1 hq k' Q H =>
        wp_call ((lits_wp hA (s := s1.dec) S1.st.kd S1.st.li q).imp (fun w s2 ⟨a1, a2, a3, a4⟩ =>
          H w s2 (S1.trans (PhS.cell hA hB' S1.st (by rw [a1]; exact .refl _) (fun q hq => a2 q fun c => hq (.inl c)) a3 (.same (ek a2)))) (fun z => hq (a4 z)) (ek a2)) fun _ _ _ x => wp_throw x)
      have fin : ∀ (o : Bool) (s2 : St σ), PhS C A env B ps n s s2 ps n P → (o = true → Expr.constsResolve env (.lit (A.lit j x)) = true) → (j = 3 → (nw x).toNat < (s2.mem 68719478152).toNat) →
          Cut C A env B ps n s (j + 6) (nw x) b c e (.lit (A.lit j x)) [4294967295, 0, 0, 0, 0, (if o then 2 else 0), nw B, nw (j + 6), nw x, b, c, e] s2 := fun o s2 S2 ho hx =>
        ⟨4294967295, 0, 0, 0, 0, _, c, ps, n, P, rfl, hps, by decide, hc, ⟨fun _ => rfl, fun q => by omega⟩, S2, (NVal.lit ho).zero _, fun q => hx (by omega)⟩
      have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · obtain ⟨n1, e1⟩ := l1 (by decide)
        nrm; skps
        refine wp_seqS (wp_popS ?_)
        skps
        refine lt (.refl h) (fun q => by rw [e1]; exact q) fun w s2 S2 hw he => wp_ite (fun _ => wp_pure ?_) fun g => wp_pure ?_
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin false s2 S2 (fun c => nomatch c) fun c => absurd c (by decide))
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin true s2 S2 (fun _ => hw g) fun c => absurd c (by decide))
      · obtain ⟨n1, e1⟩ := l1 (by decide)
        nrm; skps
        have dc : C.dom 68719478152 = true := hA _ (by decide) (by decide) (by decide)
        refine wp_seqI (fun vs s1 => vs = [4294967295, 0, 0, 0, 0, 0, nw B, nw (3 + 6), nw x, b, c, e] ∧ PhS C A env B ps n s s1 ps n P ∧ (nw x).toNat < (s1.mem 68719478152).toNat) (wp_ev (a := s.mem 68719478152) (by exact ld64_dom dc) (wp_ite (fun gk =>
          wp_upd (m := upd1 s.mem 68719478152 (nw x + 1)) (by exact st64_dom dc) (wp_pure ⟨rfl, ?_, ?_⟩)) fun gk => wp_pure ⟨rfl, .refl h, ?_⟩)) ?_
        · have o : ∀ q, q ≠ 68719478152 → upd1 s.mem 68719478152 (nw x + 1) q = s.mem q := fun q hq => upd1_ne _ _ hq
          refine PhS.cell hA hB' h (.refl _) (fun q hq => o q fun c => hq (.inr c)) (LitI_keep h.li fun q q1 q2 q3 => o q ?_) ⟨?_, .inr ⟨x, h3, h4, by show upd1 s.mem 68719478152 (nw x + 1) 68719478152 = _; exact upd1_self _ _ _⟩⟩
          · rintro rfl; revert q3; decide
          · show _ ≤ (upd1 s.mem 68719478152 (nw x + 1) 68719478152).toNat
            rw [upd1_self, nw1_nat h3]
            rw [BitVec.le_def, nw_toNat (n := x) (by omega)] at gk; omega
        · show _ < (upd1 s.mem 68719478152 (nw x + 1) 68719478152).toNat
          rw [upd1_self, nw1_nat h3, nw_toNat (n := x) (by omega)]; omega
        · rw [BitVec.le_def] at gk; exact Nat.lt_of_not_le gk
        rintro vs s1 ⟨rfl, S1, hx1⟩
        nrm
        refine wp_seqS (wp_popS ?_)
        skps
        refine lt S1 (fun q => by rw [e1]; exact q) fun w s2 S2 hw he => wp_ite (fun _ => wp_pure ?_) fun g => wp_pure ?_
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin false s2 S2 (fun c => nomatch c) fun _ => by rw [he]; exact hx1)
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin true s2 S2 (fun _ => hw g) fun _ => by rw [he]; exact hx1)
      · obtain ⟨n1, e1⟩ := l2 (by decide)
        nrm; skps
        refine wp_seqS (wp_popS ?_)
        skps
        refine lt (.refl h) (fun q => by rw [e1]; exact q) fun w s2 S2 hw he => wp_ite (fun _ => wp_pure ?_) fun g => wp_pure ?_
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin false s2 S2 (fun c => nomatch c) fun c => absurd c (by decide))
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin true s2 S2 (fun _ => hw g) fun c => absurd c (by decide))
      · obtain ⟨n1, e1⟩ := l3 (by decide)
        nrm; skps
        refine wp_seqS (wp_popS ?_)
        skps
        refine lt (.refl h) (fun q => by rw [e1]; exact q) fun w s2 S2 hw he => wp_ite (fun _ => wp_pure ?_) fun g => wp_pure ?_
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin false s2 S2 (fun c => nomatch c) fun c => absurd c (by decide))
        · refine popQ_norm (seqQ_norm ?_)
          nrm
          exact wp_pure (fin true s2 S2 (fun _ => hw g) fun c => absurd c (by decide))
  · rintro vs s1 ⟨Fr, x0, M, i, r, fl, c', ps', n', P', rfl, hi, hr, hc', hch, hS, hval, hk9⟩
    have S := hS.st
    have hcp' := S.pv.sets.cap
    have hv1 : View A (Den C s1.mem A B) (nw B) a b c' k t := view_c (view_map hv fun _ _ => hS.den) hch.1
    have hk13 : k ≤ 13 := by
      cases hv1 with
      | lit e1 e2 h1 h2 h3 h4 => omega
      | _ => decide
    have hkn : (nw k).toNat = k := nw_toNat (by omega)
    have hR : min r 65535 ≤ 65535 := Nat.min_le_right _ _
    nrm
    refine wp_seqI (fun vs s2 => vs = [Fr, x0, nw i, M, nw (min r 65535), fl, nw B, nw k, a, b, c', e] ∧ Still s1 s2) ?_ ?_
    · have hrn : (nw r).toNat = r := by unfold nw; rw [BitVec.toNat_ofNat]; omega
      refine wp_ite (fun g => wp_pure ⟨?_, rfl, rfl⟩) fun g => wp_pure ⟨?_, rfl, rfl⟩ <;> rw [BitVec.lt_def, hrn, show (65535 : W).toNat = 65535 from rfl] at g
      · rw [Nat.min_eq_right (by omega)]; rfl
      · rw [Nat.min_eq_left (by omega)]
    rintro vs s2 ⟨rfl, m2, f2⟩
    generalize min r 65535 = R at hR hval ⊢
    have hRn : (nw R).toNat = R := nw_toNat (by omega)
    nrm
    refine wp_seqI (fun vs s3 => ∃ M1, vs = [Fr, x0, nw i, M1, nw R, fl, nw B, nw k, a, b, c', e] ∧ ow M1 = (ow M).clip R ∧ Still s2 s3) ?_ ?_
    · refine wp_ite (fun g => ?_) fun g => wp_pure ⟨_, rfl, ow_clip2 (fun c => g ?_) M, rfl, rfl⟩
      · rw [BitVec.lt_def, hRn, show (64 : W).toNat = 64 from rfl] at g
        rw [hRn]
        exact wp_ite (fun _ => wp_pure ⟨_, rfl, ow_clip1 (by omega) M, rfl, rfl⟩) fun c => absurd g c
      · rw [BitVec.lt_def, hRn, show (64 : W).toNat = 64 from rfl]; omega
    rintro vs s2' ⟨M1, rfl, hM1, m2', f2'⟩
    nrm
    refine wp_seqI (fun vs s3 => ∃ F1, vs = [F1, x0, nw i, M1, nw R, fl, nw B, nw k, a, b, c', e] ∧ Fcut M1 F1 Fr.toNat ∧ Still s2' s3) ?_ ?_
    · refine wp_ite (fun g => wp_pure ⟨_, rfl, ⟨fun q => ?_, fun _ => rfl⟩, rfl, rfl⟩) fun g => wp_pure ⟨_, rfl, ⟨fun _ => rfl, fun q => ?_⟩, rfl, rfl⟩ <;>
        (rw [BitVec.lt_def, show (9223372036854775808 : W).toNat = 2 ^ 63 by decide] at g; omega)
    rintro vs s3 ⟨F1, rfl, hF1, m3, f3⟩
    have m3 : s3.mem = s1.mem := Eq.trans m3 (Eq.trans m2' m2)
    have f3 : s3.ffi = s1.ffi := Eq.trans f3 (Eq.trans f2' f2)
    have V := hval M1 F1 hM1 hF1
    have Vn := V.mask.no
    obtain ⟨o, hfl, -⟩ := V.fl
    have hf8 : fl.toNat < 8 := by rw [hfl]; exact flw_lt _ _ _
    nrm
    -- the counter and the row
    have aw1 := w1A_toNat (N := nw B) (by omega)
    have ac : (68719476744 : W).toNat = 68719476744 := rfl
    have dc : C.dom 68719476744 = true := hA _ (by decide) (by decide) (by decide)
    have d0 : C.dom (nw B) = true := hA _ (by omega) (by omega) (by omega)
    have d1 : C.dom (w1A (nw B)) = true := hA _ (by omega) (by omega) (by omega)
    obtain ⟨m4, hm4⟩ : ∃ m4, m4 = upd1 (upd1 (upd1 s1.mem 68719476744 (nw B + 16)) (nw B) (a ||| b <<< (32 : Nat))) (w1A (nw B)) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw R <<< (48 : Nat)) := ⟨_, rfl⟩
    have o4 : ∀ q : W, q.toNat ≠ 68719476744 → ¬ (B ≤ q.toNat ∧ q.toNat < B + 16) → m4 q = s1.mem q := fun q q1 q2 => by
      rw [hm4, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
    have w4 : m4 (w1A (nw B)) = c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw R <<< (48 : Nat) := by rw [hm4]; exact upd1_self _ _ _
    have v4 : m4 (nw B) = a ||| b <<< (32 : Nat) := by rw [hm4, upd1_ne _ _ (ne_of_toNat (by omega))]; exact upd1_self _ _ _
    have c4 : m4 68719476744 = nw (B + 16) := by rw [hm4, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]; exact (BitVec.ofNat_add ..).symm
    refine wp_upd (m := upd1 s1.mem 68719476744 (nw B + 16)) (by show st64 C s3.mem _ _ = _; rw [m3]; exact st64_dom dc) (wp_upd (m := upd1 (upd1 s1.mem 68719476744 (nw B + 16)) (nw B) (a ||| b <<< (32 : Nat)))
      (by exact st64_dom d0) (wp_upd (m := m4) (by rw [hm4]; exact st64_dom d1) (wp_seqS (wp_popS ?_))))
    have wm1 := S.wm; unfold WmN at wm1
    have e840 : (68719476840 : W).toNat = 68719476840 := rfl
    have wm4e : m4 68719476840 = s1.mem 68719476840 := o4 _ (by omega) (by omega)
    have wm4 : WmN m4 := by unfold WmN; rw [wm4e]; exact wm1
    have mk4 : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → MW C s1.mem N' M' F' → MW C m4 N' M' F' := fun N' M' F' n1 n2 na hM => by
      have a5 := mk_ad n1 n2; have a6 := align8_toNat (N' >>> (2 : Nat) + 536870912)
      refine hM.keep n2 na S.wm (o4 _ (by omega) (by omega)) (by rw [wm4e]; exact Nat.le_refl _) fun k' hk' => ?_
      have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k'); exact ⟨o4 _ (by omega) (by omega), o4 _ (by omega) (by omega)⟩
    have kidm : ∀ N' T, Den C s1.mem A B N' T → N' = 0 ∨ ∃ M' F', MW C m4 N' M' F' := fun N' T hd => by
      obtain ⟨M', F', q1, -⟩ := (S.all N' T hd).mask
      obtain ⟨_, _, _, _, r', -⟩ := hd.view
      exact .inr ⟨M', F', mk4 N' M' F' r'.lo r'.hi r'.al q1⟩
    -- the children that may share a mask
    refine wp_seqI (fun vs s4 => ∃ x y z, vs = [z, y, x, F1, x0, nw i, M1, nw R, fl, nw B, nw k, a, b, c', e] ∧ (x = 0 ∨ ∃ M' F', MW C m4 x M' F') ∧ (y = 0 ∨ ∃ M' F', MW C m4 y M' F') ∧ (z = 0 ∨ ∃ M' F', MW C m4 z M' F') ∧ s4.mem = m4 ∧ s4.ffi = s1.ffi) ?_ ?_
    · refine wp_ite (fun g1 => wp_ite (fun g2 => ?_) fun _ => wp_pure ⟨0, 0, 0, rfl, .inl rfl, .inl rfl, .inl rfl, rfl, f3⟩) fun _ => wp_pure ⟨0, 0, 0, rfl, .inl rfl, .inl rfl, .inl rfl, rfl, f3⟩
      rw [BitVec.le_def, hkn, show (4 : W).toNat = 4 from rfl] at g1
      rw [BitVec.le_def, hkn, show (7 : W).toNat = 7 from rfl] at g2
      obtain ⟨F, E, hF, hE, hw⟩ := view_bin hv1 ⟨g1, g2⟩
      refine wp_ite (fun g3 => wp_pure ⟨a, b, c', rfl, kidm _ _ hF, kidm _ _ hE, ?_, rfl, f3⟩) fun _ => wp_pure ⟨a, b, 0, rfl, kidm _ _ hF, kidm _ _ hE, .inl rfl, rfl, f3⟩
      have g3 := congrArg BitVec.toNat g3
      rw [hkn, show (7 : W).toNat = 7 from rfl] at g3
      rcases hw with ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, V, hV, -⟩
      · omega
      · omega
      · omega
      · exact kidm _ _ hV
    rintro vs s4 ⟨x, y, z, rfl, hx, hy, hz, q4, f4⟩
    nrm
    refine wp_seqI (fun vs s5 => ∃ y, vs = [z, y, x, F1, x0, nw i, M1, nw R, fl, nw B, nw k, a, b, c', e] ∧ (y = 0 ∨ ∃ M' F', MW C m4 y M' F') ∧ s5.mem = m4 ∧ s5.ffi = s1.ffi) ?_ ?_
    · refine wp_ite (fun g => wp_pure ⟨b, rfl, ?_, q4, f4⟩) fun _ => wp_pure ⟨y, rfl, hy, q4, f4⟩
      have g := congrArg BitVec.toNat g
      rw [hkn, show (12 : W).toNat = 12 from rfl] at g
      subst g
      obtain ⟨E, hE⟩ := view_12 hv1
      exact kidm _ _ hE
    clear hy
    rintro vs s5 ⟨y, rfl, hy, q5, f5⟩
    nrm
    refine wp_call ((nd_setmask_wp (s := s5.dec) (N := nw B) (M := M1) (F := F1) hA hX ⟨Vn.1, by omega⟩ (by omega) (by omega) (by omega) (by show WmN s5.mem; rw [q5]; exact wm4) (by show x = 0 ∨ ∃ M' F', MW C s5.mem x M' F'; rw [q5]; exact hx) (by show y = 0 ∨ ∃ M' F', MW C s5.mem y M' F'; rw [q5]; exact hy)
      (by show z = 0 ∨ ∃ M' F', MW C s5.mem z M' F'; rw [q5]; exact hz)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s6 ⟨r1, r2, r3, r4, r5⟩
    have r1 : s6.ffi = s1.ffi := r1.trans f5
    have r3 : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → N' ≠ nw B → MW C m4 N' M' F' → MW C s6.mem N' M' F' := fun N' M' F' n1 n2 na n3 hM => r3 N' M' F' n1 n2 na n3 (by show MW C s5.mem _ _ _; rw [q5]; exact hM)
    have aB4 := mk_ad (N := nw B) (by omega) (by omega)
    have aB8 := align8_toNat (nw B >>> (2 : Nat) + 536870912)
    have o6 : ∀ q : W, q.toNat ≠ (B / 4 + 536870912) / 8 * 8 → q.toNat ≠ 68719476840 → ¬ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) → ¬ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528) → s6.mem q = m4 q := fun q z1 z2 z3 z4 => by
      refine (r4 q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) fun k' _ hk' => ?_).trans (congrFun q5 q)
      have := wA_nat hk'; have := fA_nat hk'; have := align8_toNat (fA k'); exact ⟨ne_of_toNat (by omega), ne_of_toNat (by omega)⟩
    refine wp_pure (popQ_norm (seqQ_norm ?_))
    nrm
    -- the set
    have aP := psA_nat (N := nw B) (by omega)
    have aP8 := align8_toNat (psA (nw B))
    obtain ⟨m7, y1, y2, y3, y4⟩ := st32_frame (C := C) (m := s6.mem) (a := psA (nw B)) (nw i) (by omega) (hA _ (by omega) (by omega) (by omega))
    rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at y2
    refine wp_upd (m := m7) (by exact y1) ?_
    have xf7 : ∃ f, T64.Map64 C m7 xfD xfP 24 f := by
      obtain ⟨f, hf'⟩ := S.xf
      exact ⟨f, hf'.frame (layXF hA) fun q hq => by have := ownXF hq; rw [y4 q (ne_of_toNat (by omega)), o6 q (by omega) (by omega) (by omega) (by omega), o4 q (by omega) (by omega)]⟩
    -- the largest free variable
    refine wp_seqI (fun vs s8 => (∃ x0', vs = [F1, x0', nw i, M1, nw R, fl, nw B, nw k, a, b, c', e]) ∧ SameF s1.ffi s8.ffi ∧ (∀ q, ¬ T64.Own xfD xfP 24 q → s8.mem q = m7 q) ∧ ∃ f, T64.Map64 C s8.mem xfD xfP 24 f) ?_ ?_
    · refine wp_ite (fun _ => wp_pure ⟨⟨x0, rfl⟩, by show SameF s1.ffi s6.ffi; rw [r1]; exact .refl _, fun _ _ => rfl, xf7⟩) fun g => ?_
      have hfv : t.hasFvar = true := by
        rw [hfl, flw_fv] at g
        cases h : t.hasFvar
        · rw [h] at g; exact absurd rfl g
        · rfl
      obtain ⟨fx, hfx⟩ := xf7
      have get : ∀ {N' : W} {T : Expr} {s' : St σ} {k' : W → PM σ SR} {Q : SR → St σ → Prop}, Den C s1.mem A B N' T → s'.mem = m7 → s'.ffi = s1.ffi → (∀ w s'', s''.mem = m7 → s''.ffi = s1.ffi → wp (k' w) Q X s'') →
          wp (PM.call (Nm.l_tab_get C 68719482112 N') k' PM.throw) Q X s' := fun {N' T s' k' Q} hd z1 z2 H => by
        obtain ⟨_, _, _, _, r', -⟩ := hd.view
        have := r'.lo
        refine wp_call ((T64.tab_get_wp (s := s'.dec) (f := fx) (layXF hA) (by show T64.Map64 C s'.mem _ _ _ _; rw [z1]; exact hfx) (ne_of_toNat (by rw [show (0 : W).toNat = 0 from rfl]; omega))).imp (fun w s'' q => H w s'' (Eq.trans q.2.1 z1) (Eq.trans q.2.2 z2)) fun _ _ _ x => wp_throw x)
      have flr : ∀ {N' : W} {T : Expr}, Den C s1.mem A B N' T → ∃ v, ld8 C m7 (N' + 13) = some v := fun {N' T} hd => by
        obtain ⟨_, _, _, _, r', -⟩ := hd.view
        exact ⟨_, (row_rd (C := C) m7 r'.hi r'.al (dom_w1 hA r'.lo r'.hi r'.al).1).2.1⟩
      let G : List W → St σ → Prop := fun vs s' => (∃ x0', vs = [F1, x0', nw i, M1, nw R, fl, nw B, nw k, a, b, c', e]) ∧ s'.mem = m7 ∧ s'.ffi = s1.ffi
      refine wp_seqI G ?_ ?_
      · refine wp_ite (fun g13 => ?_) fun _ => wp_pure ⟨⟨x0, rfl⟩, rfl, r1⟩
        refine wp_ite (fun g12 => ?_) fun g12 => ?_
        · have g12 := congrArg BitVec.toNat g12
          rw [hkn, show (12 : W).toNat = 12 from rfl] at g12
          subst g12
          obtain ⟨E, hE⟩ := view_12 hv1
          exact get hE rfl r1 fun w s'' z1 z2 => wp_pure ⟨⟨w, rfl⟩, z1, z2⟩
        have h47 : 4 ≤ k ∧ k ≤ 7 := by
          rcases view_fv hv1 hfv with h | h | h
          · exact absurd (by rw [h]; rfl) g13
          · exact absurd (by rw [h]; rfl) g12
          · exact h
        obtain ⟨F, E, hF, hE, hw⟩ := view_bin hv1 h47
        obtain ⟨v1, hv1'⟩ := flr hF
        obtain ⟨v2, hv2'⟩ := flr hE
        refine wp_ev (a := v1) (by exact hv1') (wp_seqI G ?_ ?_)
        · exact wp_ite (fun _ => wp_pure ⟨⟨x0, rfl⟩, rfl, r1⟩) fun _ => get hF rfl r1 fun w s'' z1 z2 => wp_pure ⟨⟨w, rfl⟩, z1, z2⟩
        rintro vs s8 ⟨⟨x1, rfl⟩, z1, z2⟩
        nrm
        refine wp_ev (a := v2) (by show ld8 C s8.mem _ = _; rw [z1]; exact hv2') (wp_seqI G ?_ ?_)
        · exact wp_ite (fun _ => wp_pure ⟨⟨x1, rfl⟩, z1, z2⟩) fun _ => get hE z1 z2 fun w s'' z1 z2 => wp_ite (fun _ => wp_pure ⟨⟨w, rfl⟩, z1, z2⟩) fun _ => wp_pure ⟨⟨x1, rfl⟩, z1, z2⟩
        rintro vs s9 ⟨⟨x2, rfl⟩, z3, z4⟩
        nrm
        refine wp_ite (fun g7 => ?_) fun _ => wp_pure ⟨⟨x2, rfl⟩, z3, z4⟩
        have g7 := congrArg BitVec.toNat g7
        rw [hkn, show (7 : W).toNat = 7 from rfl] at g7
        obtain ⟨V', hV'⟩ : ∃ V', Den C s1.mem A B c' V' := by
          rcases hw with ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, V', hV', -⟩
          · omega
          · omega
          · omega
          · exact ⟨V', hV'⟩
        obtain ⟨v3, hv3'⟩ := flr hV'
        refine wp_ev (a := v3) (by show ld8 C s9.mem _ = _; rw [z3]; exact hv3') ?_
        exact wp_ite (fun _ => wp_pure ⟨⟨x2, rfl⟩, z3, z4⟩) fun _ => get hV' z3 z4 fun w s'' z1 z2 => wp_ite (fun _ => wp_pure ⟨⟨w, rfl⟩, z1, z2⟩) fun _ => wp_pure ⟨⟨x2, rfl⟩, z1, z2⟩
      rintro vs s8 ⟨⟨x1, rfl⟩, z1, z2⟩
      nrm
      refine wp_call ((T64.tab_put_wp (s := s8.dec) hX (layXF hA) (by show T64.Map64 C s8.mem _ _ _ _; rw [z1]; exact hfx) (ne_of_toNat (by rw [show (0 : W).toNat = 0 from rfl]; omega)) (by show DropOk s8.ffi _; rw [z2]; exact hf.same hS.ffi)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s9 ⟨b1, b2, b3⟩
      exact wp_pure ⟨⟨x1, rfl⟩, by rw [← z2]; exact b1, fun q hq => (b3 q hq).trans (congrFun z1 q), _, b2⟩
    rintro vs s8 ⟨⟨x1, rfl⟩, f8, o8, xf8⟩
    nrm
    -- everything together
    have o68 : ∀ q : W, q.toNat ≠ (118648471552 + B / 4) / 8 * 8 → ¬ ((68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (181196029952 ≤ q.toNat ∧ q.toNat < 181732900864)) → s8.mem q = s6.mem q := fun q z1 z2 =>
      (o8 q fun c => z2 (ownXF c)).trans (y4 q (ne_of_toNat (by omega)))
    have o18 : ∀ q, ¬ Ph2 B q → s8.mem q = s1.mem q := fun q hq => by
      unfold Ph2 at hq
      rw [o68 q (by omega) (by omega), o6 q (by omega) (by omega) (by omega) (by omega), o4 q (by omega) (by omega)]
    have e8 : s8.mem 68719476840 = s6.mem 68719476840 := o68 _ (by omega) (by omega)
    have r5' := r5; unfold WmN at r5'
    have mk8 : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → MW C s6.mem N' M' F' → MW C s8.mem N' M' F' := fun N' M' F' n1 n2 na hM => by
      have a5 := mk_ad n1 n2; have a6 := align8_toNat (N' >>> (2 : Nat) + 536870912)
      refine hM.keep n2 na r5 (o68 _ (by omega) (by omega)) (by rw [e8]; exact Nat.le_refl _) fun k' hk' => ?_
      have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k'); exact ⟨o68 _ (by omega) (by omega), o68 _ (by omega) (by omega)⟩
    have pr8 : ∀ q : W, q.toNat % 4 = 0 → 110595407872 ≤ q.toNat → q.toNat < 123480309760 → ld32 C s8.mem q = ld32 C m7 q := fun q z1 z2 z3 => by
      have := align8_toNat q; exact ld32_congr z1 (o8 _ fun c => by have := ownXF c; omega)
    obtain ⟨hrow, hfl8, hrg8⟩ := row_new (C := C) (m := s8.mem) (N := nw B) (a := a) (b := b) (c := c') (k := k) (r := R) (B := B + 16) (fl := fl) hA (by omega) (by omega) (by omega) (by omega) ha hb hc' hk13 hf8 hR
      (by rw [o68 _ (by omega) (by omega), o6 _ (by omega) (by omega) (by omega) (by omega)]; exact v4) (by rw [o68 _ (by omega) (by omega), o6 _ (by omega) (by omega) (by omega) (by omega)]; exact w4)
    obtain ⟨E1, D1⟩ := NdE.push hA S hB hrow hv1 o18 (by rw [o68 _ (by omega) (by omega), o6 _ (by omega) (by omega) (by omega) (by omega)]; exact c4)
      (fun N' M' F' n1 n2 na n3 hM => mk8 N' M' F' n1 n2 na (r3 N' M' F' n1 n2 na n3 (mk4 N' M' F' n1 n2 na hM)))
      (fun N' hN' na => by
        have a5 := psA_nat (N := N') (by omega); have a6 := align8_toNat (psA N')
        rw [pr8 _ (by omega) (by omega) (by omega), y3 _ (by omega) (ne_of_toNat (by omega))]
        exact ld32_congr (by omega) (by rw [o6 _ (by omega) (by omega) (by omega) (by omega), o4 _ (by omega) (by omega)]))
      (by unfold WmN; rw [e8]; exact r5') xf8
      ⟨⟨fl, hfl8, V.fl⟩, by rw [← V.rng]; exact hrg8, ⟨M1, F1, mk8 _ _ _ (by omega) (by omega) (by omega) r2, V.mask⟩, ⟨i, hi, (pr8 (psA (nw B)) (by omega) (by omega) (by omega)).trans y2, V.par⟩⟩
    exact wp_pure ⟨rfl, hS.ffi.trans f8, fun q z1 z2 => (o18 q z2).trans (hS.fr q z1), ⟨by rw [o18 _ (by unfold Ph2; rw [show (68719478152 : W).toNat = 68719478152 from rfl]; omega)]; exact hS.kp, by rw [o18 _ (by unfold Ph2; rw [show (68719478152 : W).toNat = 68719478152 from rfl]; omega)]; exact hk9⟩, ps', n', P', c', hS.le, hS.ext, E1, D1, hrow, hch⟩
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.nd_new_wp
