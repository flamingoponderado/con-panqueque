import ConPanqueque.Lift.Checker.ShMk

/-!
# the terms that are not applications

**`mk_wp`**: `sk_mk` and `sn_mk`: a term by its tag and the numbers of its parts.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

/-! ## The text -/

/-- One slot is looked at. -/
noncomputable def mkB (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v =>
    PM.popS List.tail
      ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS fun x =>
        (if (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 < nw 16777216 then
              PM.ev (fun s => ld64 C s.mem (((x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 + nw κ.lo) <<< (4 : Nat))) fun v =>
                if v = x.getD 5 0 then
                  PM.ev (fun s => ld64 C s.mem (((x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 + nw κ.lo) <<< (4 : Nat) + nw 8)) fun v =>
                    if v &&& nw 1099511627775 = x.getD 4 0 then PM.pure (SR.retv (((x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 + nw κ.lo) <<< (4 : Nat) >>> (4 : Nat)))
                    else PM.pure (SR.norm (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)))
                else PM.pure (SR.norm (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)))
            else PM.pure (SR.norm (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)))).seqS (appN C κ))

/-- A range under a binder. -/
noncomputable def decP (r : W) (x : List W) : PM σ SR :=
  if r = 0 then PM.pure (SR.norm (r :: x)) else if r ≠ nw 65535 then PM.pure (SR.norm ((r - nw 1) :: x)) else PM.pure (SR.norm (r :: x))

/-- The range of a projection. -/
noncomputable def mkR2 (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 7 0 = nw 12 then PM.ev (fun s => ld32 C s.mem (x.getD 9 0 <<< (4 : Nat) + nw 12)) fun y => PM.pure (SR.norm (x.set 0 (y >>> (16 : Nat))))
  else PM.pure (SR.norm x)

/-- The range of a binder. -/
noncomputable def mkR3 (C : Ctx) (x : List W) : PM σ SR :=
  if ((if x.getD 7 0 = nw 5 then (1 : W) else 0) ||| if x.getD 7 0 = nw 6 then 1 else 0) = 0 then PM.pure (SR.norm x)
  else
    PM.ev (fun s => ld32 C s.mem (x.getD 8 0 <<< (4 : Nat) + nw 12)) fun v =>
      PM.ev (fun s => ld32 C s.mem (x.getD 9 0 <<< (4 : Nat) + nw 12)) fun y =>
        PM.popS List.tail ((decP (y >>> (16 : Nat)) (x.set 0 (v >>> (16 : Nat)))).seqS fun x =>
          if x.getD 1 0 < x.getD 0 0 then PM.pure (SR.norm (x.set 1 (x.getD 0 0))) else PM.pure (SR.norm x))

/-- The range of a `let`. -/
noncomputable def mkR4 (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 7 0 = nw 7 then
    PM.ev (fun s => ld32 C s.mem (x.getD 8 0 <<< (4 : Nat) + nw 12)) fun v =>
      PM.ev (fun s => ld32 C s.mem (x.getD 9 0 <<< (4 : Nat) + nw 12)) fun y =>
        PM.popS List.tail
          ((if (x.set 0 (v >>> (16 : Nat))).getD 0 0 < y >>> (16 : Nat) then PM.pure (SR.norm (y >>> (16 : Nat) :: (x.set 0 (v >>> (16 : Nat))).set 0 (y >>> (16 : Nat))))
              else PM.pure (SR.norm (y >>> (16 : Nat) :: x.set 0 (v >>> (16 : Nat))))).seqS
            fun x =>
            PM.ev (fun s => ld32 C s.mem (x.getD 11 0 <<< (4 : Nat) + nw 12)) fun y =>
              PM.popS List.tail ((decP (y >>> (16 : Nat)) x).seqS fun x => if x.getD 2 0 < x.getD 0 0 then PM.pure (SR.norm (x.set 2 (x.getD 0 0))) else PM.pure (SR.norm x)))
  else PM.pure (SR.norm x)

/-- It is not there: it is made. -/
noncomputable def mkE (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun x => ld64 C x.mem (nw κ.cn)) fun v =>
    if nw (κ.lo + 8388592) ≤ v then PM.throw (nm [69, 114, 114]) 11
    else
      PM.upd (fun x_1 => st32 C x_1 (x.getD 1 0) (x.getD 0 0 ||| v - nw κ.lo))
        (PM.popS (fun vs => vs.tail.tail)
          ((if x.getD 5 0 = nw 1 then
                if nw 65535 < x.getD 6 0 + nw 1 then PM.pure (SR.norm (nw 65535 :: v :: x)) else PM.pure (SR.norm ((x.getD 6 0 + nw 1) :: v :: x))
              else PM.pure (SR.norm (0 :: v :: x))).seqS
            fun x => (mkR2 C x).seqS fun x => (mkR3 C x).seqS fun x => (mkR4 C x).seqS fun x =>
              finP C κ (x.getD 1 0) (x.getD 6 0) (x.getD 5 0 ||| x.getD 0 0 <<< (48 : Nat)) 1 x))

/-- The text of `sk_mk` and `sn_mk`. -/
noncomputable def mkP (C : Ctx) (κ : Kd) (a0 a1 a2 a3 : W) : PM σ W :=
  PM.ev (fun s => ld64 C s.mem (nw κ.sh)) fun v =>
    if BitVec.toNat v < 64 then
      ((PM.while (fun _ _ => some 1) (mkB C κ)
              [(((a1 ||| a2 <<< (32 : Nat)) ^^^ ((a3 ||| a0 <<< (32 : Nat)) - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485 &&& 63) <<< (26 : Nat),
                nw κ.T + (((a1 ||| a2 <<< (32 : Nat)) ^^^ ((a3 ||| a0 <<< (32 : Nat)) - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485) >>> BitVec.toNat v <<< (2 : Nat),
                ((a1 ||| a2 <<< (32 : Nat)) ^^^ ((a3 ||| a0 <<< (32 : Nat)) - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485,
                a3 ||| a0 <<< (32 : Nat), a1 ||| a2 <<< (32 : Nat), a0, a1, a2, a3]).seqS (mkE C κ)).retS
    else PM.fault

theorem sk_mk_eq (C : Ctx) (t a b c : W) : Nm.l_sk_mk (σ := σ) C t a b c = mkP C kK t a b c := rfl
theorem sn_mk_eq (C : Ctx) (t a b c : W) : Nm.l_sn_mk (σ := σ) C t a b c = mkP C kN t a b c := rfl

/-! ## Ranges -/

/-- The cell with the range of a term, in a memory with the same rows. -/
theorem Inv.rng_rd {p : Pm} (hC : Dm p.C) {m m' : W → W} {g : Gs} (h : Inv p m g) {a : Nat} {F : Expr} (ha : g.D a = some F) (e : m' (nw (16 * a + 8)) = m (nw (16 * a + 8))) :
    ∃ v, ld32 p.C m' (nw a <<< (4 : Nat) + nw 12) = some v ∧ v >>> (16 : Nat) = nw (NM.rng F) := by
  obtain ⟨aa, ab, ac, at', afl, arg, aw, ar, aq, -⟩ := h.rows.row a _ ha
  have q := (h.rows.Rng ha).ad; have := aw.c; have := aw.t; have := aw.fl; have := aw.rg
  refine ⟨_, by rw [sh4' q.1, ld32_nw hC (by omega) (by omega) (by omega), ite_eq_right (by omega)], ?_⟩
  refine nw_eq ?_
  rw [show 16 * a + 12 - 4 = 16 * a + 8 by omega, BitVec.toNat_ushiftRight, hi_nat, e, aw.w2, Nat.shiftRight_eq_div_pow, ← aq]; omega

theorem dec_wp {X : MlS → W → St σ → Prop} {s : St σ} {r : Nat} (hr : r ≤ 65535) (x : List W) : wp (decP (nw r) x) (normQ fun vs s' => vs = nw (r - 1 + r / 65535) :: x ∧ s = s') X s := by
  unfold decP
  refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_ite (fun q' => wp_pure ⟨?_, rfl⟩) fun q' => wp_pure ⟨?_, rfl⟩
  · obtain rfl := (nw_iff (b := 0) (by omega) (by omega)).1 q; rfl
  · have h0 : r ≠ 0 := fun c => q (by rw [c]; rfl)
    have h1 : r ≠ 65535 := fun c => q' (by rw [c])
    rw [nw_sub (by omega) (by omega)]; congr 2; omega
  · obtain rfl := (nw_iff (b := 65535) (by omega) (by omega)).1 (Classical.not_not.1 q'); rfl

theorem tag56 {t : Nat} (ht : t < 2 ^ 8) : ((if nw t = nw 5 then (1 : W) else 0) ||| if nw t = nw 6 then 1 else 0) = 0 ↔ t ≠ 5 ∧ t ≠ 6 := by
  by_cases h5 : t = 5
  · subst h5; rw [ite_eq_left rfl, ite_eq_right (nw_ne (by decide) (by decide) (by decide))]; exact ⟨fun c => absurd c (by decide), fun c => absurd rfl c.1⟩
  · rw [ite_eq_right (nw_ne (by omega) (by decide) h5)]
    by_cases h6 : t = 6
    · subst h6; rw [ite_eq_left rfl]; exact ⟨fun c => absurd c (by decide), fun c => absurd rfl c.2⟩
    · rw [ite_eq_right (nw_ne (by omega) (by decide) h6)]; exact ⟨fun _ => ⟨h5, h6⟩, fun _ => by decide⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {t : Nat} {K : List W → PM σ SR} {Q : SR → St σ → Prop}

theorem r2_skip {x : List W} (hx : x.getD 7 0 = nw t) (ht : t < 2 ^ 8) (h : t ≠ 12) (hK : wp (K x) Q X s) : wp ((mkR2 C x).seqS K) Q X s := by
  unfold mkR2; rw [hx, ite_eq_right (nw_ne (by omega) (by decide) h)]; exact wp_seqS (wp_pure hK)
theorem r3_skip {x : List W} (hx : x.getD 7 0 = nw t) (ht : t < 2 ^ 8) (h : t ≠ 5 ∧ t ≠ 6) (hK : wp (K x) Q X s) : wp ((mkR3 C x).seqS K) Q X s := by
  unfold mkR3; rw [hx, ite_eq_left ((tag56 ht).2 h)]; exact wp_seqS (wp_pure hK)
theorem r4_skip {x : List W} (hx : x.getD 7 0 = nw t) (ht : t < 2 ^ 8) (h : t ≠ 7) (hK : wp (K x) Q X s) : wp ((mkR4 C x).seqS K) Q X s := by
  unfold mkR4; rw [hx, ite_eq_right (nw_ne (by omega) (by decide) h)]; exact wp_seqS (wp_pure hK)

/-- The larger of two ranges. -/
theorem max_nw {a b : Nat} (ha : a ≤ 65535) (hb : b ≤ 65535) : (nw a < nw b → nw b = nw (max a b)) ∧ (¬ nw a < nw b → nw a = nw (max a b)) :=
  ⟨fun h => by rw [nw_lt (by omega) (by omega)] at h; congr 1; omega, fun h => by rw [nw_lt (by omega) (by omega)] at h; congr 1; omega⟩

/-- Where the cell of a range can be read. -/
def RgAt (C : Ctx) (s : St σ) (a : Nat) (r : Nat) : Prop := r ≤ 65535 ∧ ∃ v, ld32 C s.mem (nw a <<< (4 : Nat) + nw 12) = some v ∧ v >>> (16 : Nat) = nw r

variable {a b c ra rb rc : Nat} {q0 q1 q2 q3 q4 q5 q6 : W}

theorem r2_do (hb : RgAt C s b rb) (hK : wp (K [nw rb, q1, q2, q3, q4, q5, q6, nw 12, nw a, nw b, nw c]) Q X s) : wp ((mkR2 C [q0, q1, q2, q3, q4, q5, q6, nw 12, nw a, nw b, nw c]).seqS K) Q X s := by
  obtain ⟨-, v, e1, e2⟩ := hb
  unfold mkR2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  rw [ite_eq_left trivial]
  refine wp_seqS (wp_ev e1 (wp_pure ?_))
  rw [e2]; exact hK

theorem r3_do (ht : t = 5 ∨ t = 6) (ha : RgAt C s a ra) (hb : RgAt C s b rb) (hK : wp (K [nw (max ra (rb - 1 + rb / 65535)), q1, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]) Q X s) :
    wp ((mkR3 C [q0, q1, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]).seqS K) Q X s := by
  obtain ⟨l1, v, e1, e2⟩ := ha
  obtain ⟨l2, w, e3, e4⟩ := hb
  unfold mkR3
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  rw [ite_eq_right fun c => by have := (tag56 (by omega)).1 c; omega]
  refine wp_seqM (fun vs s' => vs = [nw (max ra (rb - 1 + rb / 65535)), q1, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c] ∧ s = s') ?_ (by rintro _ _ ⟨rfl, rfl⟩; exact hK)
  refine wp_ev e1 (wp_ev e3 (wp_popS ?_))
  rw [e2, e4]
  refine wp_seqM _ (dec_wp l2 _) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  have hm := max_nw (a := ra) (b := rb - 1 + rb / 65535) l1 (by omega)
  refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
  · rw [hm.1 q]; rfl
  · rw [hm.2 q]; rfl

theorem r4_do (ha : RgAt C s a ra) (hb : RgAt C s b rb) (hc : RgAt C s c rc) (hK : wp (K [nw (max (max ra rb) (rc - 1 + rc / 65535)), q1, q2, q3, q4, q5, q6, nw 7, nw a, nw b, nw c]) Q X s) :
    wp ((mkR4 C [q0, q1, q2, q3, q4, q5, q6, nw 7, nw a, nw b, nw c]).seqS K) Q X s := by
  obtain ⟨l1, v, e1, e2⟩ := ha
  obtain ⟨l2, w, e3, e4⟩ := hb
  obtain ⟨l3, u, e5, e6⟩ := hc
  unfold mkR4
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  rw [ite_eq_left trivial]
  refine wp_seqM (fun vs s' => vs = [nw (max (max ra rb) (rc - 1 + rc / 65535)), q1, q2, q3, q4, q5, q6, nw 7, nw a, nw b, nw c] ∧ s = s') ?_ (by rintro _ _ ⟨rfl, rfl⟩; exact hK)
  refine wp_ev e1 (wp_ev e3 (wp_popS ?_))
  rw [e2, e4]
  have hm := max_nw (a := ra) (b := rb) l1 l2
  refine wp_seqM (fun vs s' => vs = [nw rb, nw (max ra rb), q1, q2, q3, q4, q5, q6, nw 7, nw a, nw b, nw c] ∧ s = s') (wp_ite (fun q => wp_pure ⟨by rw [← hm.1 q], rfl⟩) fun q => wp_pure ⟨by rw [← hm.2 q], rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev e5 (wp_popS ?_)
  rw [e6]
  refine wp_seqM _ (dec_wp l3 _) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  have hm := max_nw (a := max ra rb) (b := rc - 1 + rc / 65535) (by omega) (by omega)
  refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
  · rw [hm.1 q]; rfl
  · rw [hm.2 q]; rfl
end

/-- **The range that the text computes is the term's.** -/
theorem rng_wp {C : Ctx} {X : MlS → W → St σ → Prop} {D : Nat → Option Expr} {A : Atoms} {s : St σ} (hrd : ∀ k F, D k = some F → RgAt C s k (NM.rng F)) {n t a b c : Nat} {e : Expr} (ht : t < 2 ^ 8) (h4 : t ≠ 4) (ha : a < 2 ^ 32)
    (hr : Rd D A n t a b c e) (v q2 q3 q4 q5 q6 : W) {Q : SR → St σ → Prop} {K : List W → PM σ SR} (hK : wp (K [nw (NM.rng e), v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]) Q X s) :
    wp ((if nw t = nw 1 then
            if nw 65535 < nw a + nw 1 then PM.pure (SR.norm [nw 65535, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]) else PM.pure (SR.norm [nw a + nw 1, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c])
          else PM.pure (SR.norm [0, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c])).seqS
        fun x => (mkR2 C x).seqS fun x => (mkR3 C x).seqS fun x => (mkR4 C x).seqS K) Q X s := by
  have z : NM.rng e = 0 → t ≠ 1 → t ≠ 5 → t ≠ 6 → t ≠ 7 → t ≠ 12 → wp ((if nw t = nw 1 then
            if nw 65535 < nw a + nw 1 then PM.pure (SR.norm [nw 65535, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]) else PM.pure (SR.norm [nw a + nw 1, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c])
          else PM.pure (SR.norm [0, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c])).seqS
        fun x => (mkR2 C x).seqS fun x => (mkR3 C x).seqS fun x => (mkR4 C x).seqS K) Q X s := fun e0 t1 t5 t6 t7 t12 => by
    rw [ite_eq_right (nw_ne (by omega) (by decide) t1)]
    refine wp_seqS (wp_pure (r2_skip rfl ht t12 (r3_skip rfl ht ⟨t5, t6⟩ (r4_skip rfl ht t7 ?_))))
    rw [e0] at hK; exact hK
  have k0 : ∀ t, t < 2 ^ 8 → t ≠ 1 → ∀ {Q : SR → St σ → Prop} {K : List W → PM σ SR}, wp (K [0, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]) Q X s → wp ((if nw t = nw 1 then
            if nw 65535 < nw a + nw 1 then PM.pure (SR.norm [nw 65535, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c]) else PM.pure (SR.norm [nw a + nw 1, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c])
          else PM.pure (SR.norm [0, v, q2, q3, q4, q5, q6, nw t, nw a, nw b, nw c])).seqS K) Q X s := fun t ht t1 Q K h => by
    rw [ite_eq_right (nw_ne (by omega) (by decide) t1)]; exact wp_seqS (wp_pure h)
  cases hr with
  | app => exact absurd rfl h4
  | bvar =>
    rw [ite_eq_left rfl, nw_add]
    refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_)
    · refine r2_skip (t := 1) rfl ht (by decide) (r3_skip (t := 1) rfl ht (by decide) (r4_skip (t := 1) rfl ht (by decide) ?_))
      have q := (nw_lt (by omega) (by omega)).1 q
      rwa [show NM.rng (.bvar a) = 65535 by show min (a + 1) 65535 = _; omega] at hK
    · refine r2_skip (t := 1) rfl ht (by decide) (r3_skip (t := 1) rfl ht (by decide) (r4_skip (t := 1) rfl ht (by decide) ?_))
      rw [nw_lt (by omega) (by omega)] at q
      rwa [show NM.rng (.bvar a) = a + 1 by show min (a + 1) 65535 = _; omega] at hK
  | lam h1 h2 _ _ => exact k0 5 ht (by decide) (r2_skip (t := 5) rfl ht (by decide) (r3_do (.inl rfl) (hrd _ _ h1) (hrd _ _ h2) (r4_skip (t := 5) rfl ht (by decide) hK)))
  | pi h1 h2 _ _ => exact k0 6 ht (by decide) (r2_skip (t := 6) rfl ht (by decide) (r3_do (.inr rfl) (hrd _ _ h1) (hrd _ _ h2) (r4_skip (t := 6) rfl ht (by decide) hK)))
  | letE h1 h2 h3 _ _ _ => exact k0 7 ht (by decide) (r2_skip (t := 7) rfl ht (by decide) (r3_skip (t := 7) rfl ht (by decide) (r4_do (hrd _ _ h1) (hrd _ _ h2) (hrd _ _ h3) hK)))
  | proj _ h1 _ => exact k0 12 ht (by decide) (r2_do (hrd _ _ h1) (r3_skip (t := 12) rfl ht (by decide) (r4_skip (t := 12) rfl ht (by decide) hK)))
  | _ => exact z rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The function -/

theorem mk_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) {κ : Kd} {g : Gs} {nx : Nat} (hi : κ.In g nx) {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName)
    {t a b c : Nat} {E : Nat → Expr} (ht : t < 2 ^ 8) (h4 : t ≠ 4) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hr : Rd g.D g.A nx t a b c (E nx)) (hu : ∀ n e, Rd g.D g.A n t a b c e → e = E n) (hv : κ = kN ↔ (E nx).hasFvar = true) :
    wp (mkP p.C κ (nw t) (nw a) (nw b) (nw c)) (MkN p s g E) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨e1, x1, x2, -, -⟩ := h.nxt hi
  obtain ⟨bits, b1, b2, b3, b4⟩ := (h.hsh hi).ex
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  have hit : ∀ n, κ.lo < n → n < nx → s.mem (nw (16 * n)) = nw (a + 2 ^ 32 * b) → s.mem (nw (16 * n + 8)) &&& nw 1099511627775 = nw (c + 2 ^ 32 * t) → g.D n = some (E n) := fun n q1 q2 q3 q4 => by
    obtain ⟨e, a', b', c', t', rg', r1, r2, r3, r4⟩ := h.look hi q1 q2
    have := r3.a; have := r3.b; have := r3.c; have := r3.t; have := r3.rg
    rw [nw_eq r3.w1] at q3
    obtain ⟨rfl, rfl⟩ := pair_inj r3.a r3.b ha hb q3
    rw [nw_eq r3.w2] at q4
    have q4 := (nw_and (k := 40) (by omega)).symm.trans q4
    rw [show (c' + 2 ^ 32 * t' + 2 ^ 40 * 0 + 2 ^ 48 * rg') % 2 ^ 40 = c' + 2 ^ 32 * t' by omega] at q4
    obtain ⟨rfl, rfl⟩ := pair_inj r3.c (by omega) hc (by omega) q4
    rw [r1, hu _ _ r4]
  unfold mkP
  rw [pair_or ha hb, pair_or hc (by omega)]
  generalize hk0 : nw (a + 2 ^ 32 * b) = k0
  generalize hk1 : nw (c + 2 ^ 32 * t) = k1
  refine wp_ev (ld64_nw hC h8 h1 (by omega)) ?_
  rw [b3, nw64 (by omega), ite_eq_left (by omega)]
  generalize (k0 ^^^ (k1 - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485 = hs
  obtain ⟨j0, hj0, ej0⟩ := slot_ix κ.T (by omega) hs (bits := bits) (by omega) b2
  rw [ej0]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ j, j < 2 ^ bits ∧ vs = [(hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, k1, k0, nw t, nw a, nw b, nw c] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨j0, hj0, rfl, rfl, rfl⟩
  rintro _ ⟨m1, c1', f1⟩ ⟨j, hj, rfl, hm1, hf1⟩
  obtain rfl : m1 = s.mem := hm1
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
  unfold mkB
  simp only [List.getD_cons_zero, List.getD_cons_succ, St.dec]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun h0 => wp_pure ?_)))
  · -- it is not there
    show wp (mkE p.C κ [(hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, k1, k0, nw t, nw a, nw b, nw c]) _ X _
    have h63 := Nat.mod_lt hs.toNat (show 0 < 64 by decide)
    unfold mkE
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (ld64_nw hC c8 c1 (by omega)) ?_
    rw [e1]
    generalize hbd : κ.lo + 8388592 = bd
    refine wp_ite (fun _ => wp_throw (hY.ex' h hf _ rfl hf1)) fun hx => ?_
    have hx : nx < κ.lo + 8388592 := by
      by_cases c : nx < κ.lo + 8388592
      · exact c
      · exact absurd ((nw_le (by omega) (by omega)).2 (by omega)) hx
    rw [nw_sub (by omega) (by omega), tag_val _ (by omega)]
    refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (wp_popS ?_)
    have hrd : ∀ k F, g.D k = some F → RgAt p.C (St.mk (w32 s.mem (κ.T + 4 * j) (nw (nx - κ.lo + 2 ^ 26 * (hs.toNat % 64)))) (c1' - 1) f1) k (NM.rng F) := fun k F hk => by
      have := h.rows.Rng hk; unfold Rng at this
      exact ⟨NM.rng_le F, h.rng_rd hC hk (w32_ne _ (by omega) (by omega) (by omega))⟩
    have hrg := NM.rng_le (E nx)
    refine rng_wp hrd ht h4 ha hr (nw nx) _ _ _ _ _ ?_
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← hk1, w2_or hc ht (by omega)]
    refine (fin_wp (i := 1) (x := [nw (NM.rng (E nx)), nw nx, (hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, nw (c + 2 ^ 32 * t), k0, nw t, nw a, nw b, nw c]) (t := t) (rg := NM.rng (E nx)) (E := E) hY hi h
      (s := St.mk (w32 s.mem (κ.T + 4 * j) (nw (nx - κ.lo + 2 ^ 26 * (hs.toNat % 64)))) (c1' - 1) f1) hf1 hf (j := j) (v := nx - κ.lo + 2 ^ 26 * (hs.toNat % 64)) (by omega) (by omega) (by omega) rfl hx ha hb hc ht hr rfl hv rfl hk0.symm rfl).imp
      (fun r s' hr => by cases r <;> first | exact hr | exact hr.elim) fun _ _ _ x => x
  · -- what the slot names
    refine wp_seqI (fun vs s' => ∃ z, vs = [z, (hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, k1, k0, nw t, nw a, nw b, nw c] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
      generalize hz : nw (rd s.mem (κ.T + 4 * j)) ^^^ (hs &&& 63) <<< (26 : Nat) = z
      refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨z, rfl, rfl, hf1⟩
      have q := (BitVec.lt_def).1 q
      rw [nw64 (by decide)] at q
      have hd := tag_xor hs (rd_lt s.mem (κ.T + 4 * j)) (hz.trans (nw_self z).symm) (by omega)
      rcases b4 j hj with r | ⟨n, r1, r2, r3⟩
      · exact absurd (by rw [r]; rfl) h0
      have ez : z + nw κ.lo = nw n := by rw [← nw_self z, nw_add]; congr 1; omega
      rw [ez, nw_shl (by omega), nw_shr (by omega), nw_add, show 2 ^ 4 * n / 2 ^ 4 = n by omega, show 2 ^ 4 * n = 16 * n by omega]
      refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨z, rfl, rfl, hf1⟩)
      refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun q2 => wp_pure ?_) fun _ => wp_pure ⟨z, rfl, rfl, hf1⟩)
      exact MkN.same h (hit n r1 r2 (q1.trans hk0.symm) (q2.trans hk1.symm)) rfl hf1
    · rintro _ ⟨m2, c2', f2⟩ ⟨z, rfl, hm2, hf2⟩
      obtain rfl : m2 = s.mem := hm2
      unfold appN
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, nw_add]
      refine wp_ev ((ld64_nw hC h8 h1 (by omega)).trans (congrArg some b3)) ?_
      rw [nw_sub (by omega) (by omega), show 64 - (64 - bits) = bits by omega, nw64 (by omega), ite_eq_left (by omega), nw_shl (by omega), nw_add]
      refine wp_ite (fun _ => wp_pure ⟨0, by omega, rfl, rfl, hf2⟩) fun q => wp_pure ⟨j + 1, ?_, by rw [show κ.T + 4 * j + 4 = κ.T + 4 * (j + 1) by omega]; rfl, rfl, hf2⟩
      by_cases c' : j + 1 = 2 ^ bits
      · exact absurd (by rw [← c']; congr 1; omega) q
      · omega
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.rng_wp
#print axioms ConPanqueque.Lift.Sh.mk_wp
