import ConPanqueque.NM.L2.Knot
import ConPanqueque.NM.S.Conv

/-!
# NM/L2/Conv: conversion on the flat stores: the pair caches, `cv`, the fuel knot of
conversion, and the tower that ties it with the knot of inference

* `getPos2`/`putPos2`, `getNeg2`/`putNeg2` (`sim_getPos`, `sim_putPos`, …): **the pair caches**
  (`T_POS`, `T_NEG` with `PDB`, `T_PX`; `pair_hit`, `pair_store` of `14_cv.pk:3-48`) as the
  lists L1 has: every verdict of an unordered pair, untyped or at a type id.  `posHit2`,
  `negHit2` are L1's `posHit`, `negHit` on ids (`posHit_abs`, `negHit_abs`, by injectivity of
  value ids).
* `cvShell`, **`sim_cvShell`**: `cv(a, b, ty)` (`14_cv.pk:51-77`): identity, the two caches,
  `cv_main` (closure congruence, the tag test before `is_proof`, `whnf_core` of both sides,
  `cv_lazy`), the store.  Against L1's `convTS` at fuel `n + 1` (`convTS_succ`).
* `CvArms`, `CvArms.OK`: the rules of conversion that are not yet flat text, each with its
  statement against the L1 text: the closure and origin congruence under the in-progress guard
  (`sameCS`), one round of `lazy_delta` (`lazyS`), the unconditional comparison (`convUS`).
* `convT2`/`lazy2`/`convU2`, **`knotCv_sim`**: the fuel knot of conversion, call for call like
  L1's `convTS`/`lazyS`/`convUS`.
* `Orc6`, `Orc6.OK`: the flat image of L1's oracle `OracleS` (all six fields).  `Parts`,
  `Parts.OK`: everything of the machine that is still a parameter, as functions of the oracle
  of the level below (ι and the literal projections, the four arms of inference, the three arms
  of conversion, `is_proof`, `iota_case3`, `major_is_proof`).
* `step2`, `orcAt2`, **`tower_ok`**: **how the two knots are tied.**  L1 ties them by oracle
  LEVELS (`oracleAtS`): the machine of level `j + 1` (reduction, inference, conversion, each a
  fuel knot at fuel `j`) calls the conversion, the check, the cheap inference and `is_proof` of
  level `j` as its oracle.  The flat machine is the same tower: `orcAt2 (j + 1)` is built from
  the flat knots over `orcAt2 j`, and `tower_ok` is the induction on `j` that every level
  simulates `machineOracleS` of that level.  **`knot2_tower`**: `knot2_flat` without the
  hypothesis `CvSim` (and with `Sub.OK`, `Arms.OK` asked of `Parts`).
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-! ## Small rules -/

/-- A precondition that growth keeps. -/
def Mono (P : State → Prop) : Prop := ∀ s s', Inv s → s.Le s' → P s → P s'

/-- `Sim.bind` under a precondition that growth keeps. -/
theorem Sim.bindM {P : State → Prop} {m2 : K α} {mS : NM.M St β} {f2 : α → K γ}
    {fS : β → NM.M St δ} {R : State → α → β → Prop} {Q : State → γ → δ → Prop} (hP : Mono P)
    (h1 : Sim env tr P m2 mS R)
    (h2 : ∀ a b, Sim env tr (fun s => R s a b ∧ P s) (f2 a) (fS b) Q) :
    Sim env tr P (m2 >>= f2) (mS >>= fS) Q :=
  Sim.bind h1 fun a b => (h2 a b).pre fun s _ h =>
    ⟨h.1, h.2.elim fun s0 h0 => hP s0 s h0.1 h0.2.2 h0.2.1⟩

/-- The relation of two verdicts. -/
abbrev BR : State → Bool → Bool → Prop := fun _ r r' => r' = r

/-- An optional type id denotes an optional type value. -/
def OTR (s : State) (A : Option Nat) (T : Option Val) : Prop :=
  (∀ t, A = some t → VOK s t) ∧ A.map (absV s) = T

theorem OTR.mono {s s' : State} {A : Option Nat} {T : Option Val} (hwf : s.WF) (hle : s.Le s')
    (h : OTR s A T) : OTR s' A T := by
  refine ⟨fun t ht => (h.1 t ht).mono hle, ?_⟩
  cases A with
  | none => exact h.2
  | some t => rw [← h.2]; simp only [Option.map_some]; rw [absV_le' hwf hle (h.1 t rfl).2]

theorem OTR.none {s : State} : OTR s none none := ⟨fun _ h => (nomatch h), rfl⟩

theorem OTR.some {s : State} {t : Nat} {X : Val} (h : VR s t X) : OTR s (some t) (some X) :=
  ⟨fun _ e => Option.some.inj e ▸ h.1, by simp only [Option.map_some]; rw [h.2]⟩

/-- The operands of a typed comparison. -/
def CP (a b : Nat) (A : Option Nat) (X Y : Val) (T : Option Val) (s : State) : Prop :=
  VR s a X ∧ VR s b Y ∧ OTR s A T

theorem CP.mono {a b : Nat} {A : Option Nat} {X Y : Val} {T : Option Val} :
    Mono (CP a b A X Y T) := fun _ _ hI hle h =>
  ⟨h.1.mono hI.wf hle, h.2.1.mono hI.wf hle, h.2.2.mono hI.wf hle⟩

/-- A typed conversion function simulates L1's. -/
def TCvSim (env : Env) (tr : Nat → Option Snap) (cv2 : Nat → Nat → Option Nat → K Bool)
    (cvS : Val → Val → Option Val → NM.M St Bool) : Prop :=
  ∀ a b A X Y T, Sim env tr (CP a b A X Y T) (cv2 a b A) (cvS X Y T) BR

/-- A proof test simulates L1's. -/
def PrfSim (env : Env) (tr : Nat → Option Snap) (isp2 : Nat → K Bool)
    (ispS : Val → NM.M St Bool) : Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (isp2 v) (ispS X) BR

theorem optMap_inj {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {o A : Option Nat}
    (ho : ∀ T, o = some T → VOK s T) (hA : ∀ T, A = some T → VOK s T) :
    o.map (absV s) = A.map (absV s) ↔ o = A := by
  cases o with
  | none => cases A <;> simp
  | some x =>
    cases A with
    | none => simp
    | some y =>
      simp only [Option.map_some, Option.some.injEq]
      exact absV_eq_iff hwf hinj (ho _ rfl).2 (hA _ rfl).2

/-! ## The pair caches -/

/-- `assoc2All` through a reading of the keys that is injective on the keys at hand. -/
theorem assoc2All_map {κ κ' ν ν' : Type} [DecidableEq κ] [DecidableEq κ'] (g : κ → κ')
    (h : ν → ν') (a b : κ) : ∀ l : List ((κ × κ) × ν),
      (∀ p ∈ l, (g p.1.1 = g a ↔ p.1.1 = a) ∧ (g p.1.1 = g b ↔ p.1.1 = b) ∧
        (g p.1.2 = g a ↔ p.1.2 = a) ∧ (g p.1.2 = g b ↔ p.1.2 = b)) →
      assoc2All (g a) (g b) (l.map fun p => ((g p.1.1, g p.1.2), h p.2)) =
        (assoc2All a b l).map h
  | [], _ => rfl
  | ((x, y), v) :: l, hl => by
    have ih := assoc2All_map g h a b l fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have h1 : g x = g a ↔ x = a := (hl _ List.mem_cons_self).1
    have h2 : g x = g b ↔ x = b := (hl _ List.mem_cons_self).2.1
    have h3 : g y = g a ↔ y = a := (hl _ List.mem_cons_self).2.2.1
    have h4 : g y = g b ↔ y = b := (hl _ List.mem_cons_self).2.2.2
    simp only [List.map_cons, assoc2All, h1, h2, h3, h4, ih]
    split <;> rfl

theorem assoc2All_sub {κ ν : Type} [DecidableEq κ] {a b : κ} {v : ν} :
    ∀ {l : List ((κ × κ) × ν)}, v ∈ assoc2All a b l → ∃ p ∈ l, p.2 = v
  | [], h => nomatch h
  | ((x, y), w) :: l, h => by
    rw [assoc2All] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨p, hp, e⟩ := assoc2All_sub h
        exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
    · obtain ⟨p, hp, e⟩ := assoc2All_sub h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

/-- `pair_hit(T_POS, 0, key, ty)` on the entries of the pair. -/
def posHit2 (p : List (Option Nat)) (A : Option Nat) : Bool :=
  p.any fun X => X.isNone || decide (X = A)

/-- `pair_hit(T_NEG, 1, key, ty)` on the entries of the pair. -/
def negHit2 (q : List (Option Nat)) : Option Nat → Bool
  | none => !q.isEmpty
  | some T => q.any fun X => decide (X = some T)

/-- The entries of a pair, read. -/
def PLR (s : State) (p : List (Option Nat)) (p' : List (Option Val)) : Prop :=
  p' = p.map (Option.map (absV s)) ∧ ∀ o ∈ p, ∀ T, o = some T → VOK s T

theorem posHit_abs {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {p : List (Option Nat)}
    {p' : List (Option Val)} {A : Option Nat} {T : Option Val} (hp : PLR s p p')
    (hA : OTR s A T) : posHit p' T = posHit2 p A := by
  obtain ⟨rfl, hv⟩ := hp
  obtain ⟨hAv, rfl⟩ := hA
  unfold posHit posHit2
  induction p with
  | nil => rfl
  | cons o p ih =>
    have e1 : (o.map (absV s)).isNone = o.isNone := by cases o <;> rfl
    have e2 := optMap_inj hwf hinj (hv o List.mem_cons_self) hAv
    simp only [List.map_cons, List.any_cons, e1, e2,
      ih fun o' ho' => hv o' (List.mem_cons_of_mem _ ho')]

theorem negHit_abs {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {q : List (Option Nat)}
    {q' : List (Option Val)} {A : Option Nat} {T : Option Val} (hq : PLR s q q')
    (hA : OTR s A T) : negHit q' T = negHit2 q A := by
  obtain ⟨rfl, hv⟩ := hq
  obtain ⟨hAv, rfl⟩ := hA
  cases A with
  | none => show (!_) = (!_); cases q <;> rfl
  | some x =>
    show List.any _ _ = List.any _ _
    induction q with
    | nil => rfl
    | cons o q ih =>
      have e2 := optMap_inj (A := some x) hwf hinj (hv o List.mem_cons_self) hAv
      simp only [Option.map_some] at e2
      simp only [List.map_cons, List.any_cons, e2,
        ih fun o' ho' => hv o' (List.mem_cons_of_mem _ ho')]

def getPos2 (a b : Nat) : K (List (Option Nat)) := K.read fun s => assoc2All a b s.c.t.pos

def getNeg2 (a b : Nat) : K (List (Option Nat)) := K.read fun s => assoc2All a b s.c.t.neg

/-- `pair_store(T_POS, …)`: the entry is consed, as L1 does (the cell, the list of types and
`T_PX` are the Pancake's representation of this list up to `posHit2`). -/
def putPos2 (a b : Nat) (A : Option Nat) : K Unit := fun s _ =>
  .ok () (setT (fun t => { t with pos := ((a, b), A) :: t.pos }) s) [absOrg s]

def putNeg2 (a b : Nat) (A : Option Nat) : K Unit := fun s _ =>
  .ok () (setT (fun t => { t with neg := ((a, b), A) :: t.neg }) s) [absOrg s]

theorem pairs_read {s : State} (hI : Inv s) {a b : Nat} {X Y : Val} (ha : VR s a X)
    (hb : VR s b Y) {l : List ((Nat × Nat) × Option Nat)} (hl : ∀ p ∈ l, PrOK s p) :
    PLR s (assoc2All a b l) (assoc2All X Y (l.map (absPr s))) := by
  refine ⟨?_, fun o ho T hT => ?_⟩
  · rw [← ha.2, ← hb.2]
    exact assoc2All_map (absV s) (Option.map (absV s)) a b l fun p hp =>
      ⟨absV_eq_iff hI.wf hI.inj (hl p hp).1.2 ha.1.2, absV_eq_iff hI.wf hI.inj (hl p hp).1.2 hb.1.2,
        absV_eq_iff hI.wf hI.inj (hl p hp).2.1.2 ha.1.2,
        absV_eq_iff hI.wf hI.inj (hl p hp).2.1.2 hb.1.2⟩
  · obtain ⟨p, hp, e⟩ := assoc2All_sub ho
    exact (hl p hp).2.2 T (e.trans hT)

theorem sim_getPos {a b : Nat} {X Y : Val} :
    Sim env tr (fun s => VR s a X ∧ VR s b Y) (getPos2 a b) (getPos X Y) PLR := by
  intro hh s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_⟩
  show PLR s _ (assoc2All X Y t.pos)
  rw [hT.ty.cv.pos]
  exact pairs_read hI hp.1 hp.2 hI.ty.cv.pos

theorem sim_getNeg {a b : Nat} {X Y : Val} :
    Sim env tr (fun s => VR s a X ∧ VR s b Y) (getNeg2 a b) (getNeg X Y) PLR := by
  intro hh s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_⟩
  show PLR s _ (assoc2All X Y t.neg)
  rw [hT.ty.cv.neg]
  exact pairs_read hI hp.1 hp.2 hI.ty.cv.neg

theorem sim_putPos {a b : Nat} {A : Option Nat} {X Y : Val} {T : Option Val} :
    Sim env tr (CP a b A X Y T) (putPos2 a b A) (putPos (Policy.trace tr) X Y T)
      fun _ _ _ => True := by
  intro hh s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with pos := ((a, b), A) :: t.pos }).1
  have hty : TyInv (setT (fun t => { t with pos := ((a, b), A) :: t.pos }) s) :=
    hI.ty.setT' _ rfl rfl rfl ⟨fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩
        · exact hI.ty.cv.pos p hp', hI.ty.cv.neg, hI.ty.cv.sip, hI.ty.cv.prf, hI.ty.cv.guard⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with pos := ((X, Y), T) :: t.pos, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by rw [absIo_setT]; exact hT.ty.tyio, by rw [absTf_setT]; exact hT.ty.tyf,
        by rw [absCk_setT]; exact hT.ty.chk, ?_, ?_, ?_, hT.ty.cv.sipOn, ?_,
        by rw [absGd_setT]; exact hT.ty.cv.guard⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with pos := ((X, Y), T) :: t.pos }) = _
    rw [trace_keep (st := { t with pos := ((X, Y), T) :: t.pos }) hag']
  · rw [absPr_setT]
    show ((X, Y), T) :: t.pos =
      ((absV s a, absV s b), A.map (absV s)) :: s.c.t.pos.map (absPr s)
    rw [hT.ty.cv.pos, hp.1.2, hp.2.1.2, hp.2.2.2]
  · rw [absPr_setT]; exact hT.ty.cv.neg
  · rw [absSp_setT]; exact hT.ty.cv.sip
  · rw [absPf_setT]; exact hT.ty.cv.prf

theorem sim_putNeg {a b : Nat} {A : Option Nat} {X Y : Val} {T : Option Val} :
    Sim env tr (CP a b A X Y T) (putNeg2 a b A) (putNeg (Policy.trace tr) X Y T)
      fun _ _ _ => True := by
  intro hh s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with neg := ((a, b), A) :: t.neg }).1
  have hty : TyInv (setT (fun t => { t with neg := ((a, b), A) :: t.neg }) s) :=
    hI.ty.setT' _ rfl rfl rfl ⟨hI.ty.cv.pos, fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩
        · exact hI.ty.cv.neg p hp', hI.ty.cv.sip, hI.ty.cv.prf, hI.ty.cv.guard⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with neg := ((X, Y), T) :: t.neg, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by rw [absIo_setT]; exact hT.ty.tyio, by rw [absTf_setT]; exact hT.ty.tyf,
        by rw [absCk_setT]; exact hT.ty.chk, ?_, ?_, ?_, hT.ty.cv.sipOn, ?_,
        by rw [absGd_setT]; exact hT.ty.cv.guard⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with neg := ((X, Y), T) :: t.neg }) = _
    rw [trace_keep (st := { t with neg := ((X, Y), T) :: t.neg }) hag']
  · rw [absPr_setT]; exact hT.ty.cv.pos
  · rw [absPr_setT]
    show ((X, Y), T) :: t.neg =
      ((absV s a, absV s b), A.map (absV s)) :: s.c.t.neg.map (absPr s)
    rw [hT.ty.cv.neg, hp.1.2, hp.2.1.2, hp.2.2.2]
  · rw [absSp_setT]; exact hT.ty.cv.sip
  · rw [absPf_setT]; exact hT.ty.cv.prf

/-- A verdict, then a second test only after `false`. -/
def orElse2 (r k : K Bool) : K Bool :=
  r >>= fun x =>
    match x with
    | true => pure true
    | false => k

theorem sim_orElse {pre : State → Prop} (hpre : Mono pre) {r2 k2 : K Bool}
    {rS kS : NM.M St Bool} (hr : Sim env tr pre r2 rS BR) (hk : Sim env tr pre k2 kS BR) :
    Sim env tr pre (orElse2 r2 k2) (orElseS rS kS) BR := by
  unfold orElse2 orElseS
  refine Sim.fix fun s0 hI0 hp => ?_
  refine Sim.bindF (hr.pre (by rintro s - rfl; exact hp)) fun x x' s1 hI1 hle1 hx => ?_
  subst hx
  cases x' with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false => exact hk.pre (by rintro s - rfl; exact hpre s0 s hI0 hle1 hp)

/-! ## `cv`: the shell -/

/-- Both sides are a sort or a `∀`-closure, by tag (`14_cv.pk:70-71`). -/
def skip2 (s : State) (a b : Nat) : Bool :=
  (decide ((rowD s a).kind = 1) || decide ((rowD s a).kind = 6)) &&
    (decide ((rowD s b).kind = 1) || decide ((rowD s b).kind = 6))

theorem isSortPi_kind (X : Val) :
    X.isSortPi = (decide (kindV X = 1) || decide (kindV X = 6)) := by
  cases X <;> rfl

/-- **`cv_main`** (`14_cv.pk:66-77`): the congruence of closures and origins, the tag test,
`is_proof` of the left side, `whnf_core` of both sides, `cv_lazy`. -/
def cvMain2 (same2 : Nat → Nat → K Bool) (isp2 : Nat → K Bool) (wc2 : Nat → K Nat)
    (lz2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  try2 (same2 a b) >>= fun sc =>
    match sc with
    | true => pure true
    | false =>
      (K.read (fun s => skip2 s a b) >>= fun sk => if sk then pure false else isp2 a) >>=
        fun pr =>
          match pr with
          | true => pure true
          | false => wc2 a >>= fun a₁ => wc2 b >>= fun b₁ => lz2 a₁ b₁ A

/-- **`cv(a, b, ty)`** (`14_cv.pk:51-65`). -/
def cvShell (same2 : Nat → Nat → K Bool) (isp2 : Nat → K Bool) (wc2 : Nat → K Nat)
    (lz2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  if a = b then pure true
  else
    getPos2 a b >>= fun p =>
      if posHit2 p A then pure true
      else
        getNeg2 a b >>= fun q =>
          if negHit2 q A then pure false
          else
            cvMain2 same2 isp2 wc2 lz2 a b A >>= fun r =>
              (match r with
                | true => putPos2 a b A
                | false => pick2 >>= fun z =>
                  if decide (z ≠ 0) || (A.isNone && !q.isEmpty) then pure () else putNeg2 a b A) >>=
                fun _ => pure r

/-- L1's `convTS` at fuel `n + 1`, its callees as arguments. -/
def cvMainS (P : Policy) (sameS : Val → Val → NM.M St Bool) (ispS : Val → NM.M St Bool)
    (wcS : Val → NM.M St Val) (lzS : Val → Val → Option Val → NM.M St Bool) (a b : Val)
    (A : Option Val) : NM.M St Bool :=
  tryS (pickS P) (sameS a b) >>= fun sc =>
    match sc with
    | true => pure true
    | false =>
      (if a.isSortPi && b.isSortPi then pure false else ispS a) >>= fun pr =>
        match pr with
        | true => pure true
        | false => wcS a >>= fun a₁ => wcS b >>= fun b₁ => lzS a₁ b₁ A

def cvShellS (P : Policy) (sameS : Val → Val → NM.M St Bool) (ispS : Val → NM.M St Bool)
    (wcS : Val → NM.M St Val) (lzS : Val → Val → Option Val → NM.M St Bool) (a b : Val)
    (A : Option Val) : NM.M St Bool :=
  if a = b then pure true
  else
    getPos a b >>= fun p =>
      if posHit p A then pure true
      else
        getNeg a b >>= fun q =>
          if negHit q A then pure false
          else
            cvMainS P sameS ispS wcS lzS a b A >>= fun r =>
              (match r with
                | true => putPos P a b A
                | false => pickS P >>= fun z =>
                  if decide (z ≠ 0) || (A.isNone && !q.isEmpty) then pure () else putNeg P a b A) >>=
                fun _ => pure r

theorem convTS_succ (P : Policy) (O : OracleS St) (env : Env) (n : Nat) (a b : Val)
    (A : Option Val) :
    convTS P O env (n + 1) a b A =
      cvShellS P (sameCS (inferS P O env n) O.isProof (convUS P O env n)) O.isProof
        (whnfCoreS P O env n true) (lazyS P O env n) a b A := by
  rw [convTS]; rfl

section Shell
variable {same2 : Nat → Nat → K Bool} {isp2 : Nat → K Bool} {wc2 : Nat → K Nat}
  {lz2 : Nat → Nat → Option Nat → K Bool} {sameS : Val → Val → NM.M St Bool}
  {ispS : Val → NM.M St Bool} {wcS : Val → NM.M St Val}
  {lzS : Val → Val → Option Val → NM.M St Bool}

theorem sim_cvMain (hsame : CvSim env tr same2 sameS) (hisp : PrfSim env tr isp2 ispS)
    (hwc : RedSim env tr wc2 wcS) (hlz : TCvSim env tr lz2 lzS) (a b : Nat) (A : Option Nat)
    (X Y : Val) (T : Option Val) :
    Sim env tr (CP a b A X Y T) (cvMain2 same2 isp2 wc2 lz2 a b A)
      (cvMainS (Policy.trace tr) sameS ispS wcS lzS X Y T) BR := by
  unfold cvMain2 cvMainS
  refine Sim.bindM CP.mono (sim_try ((hsame a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩)) fun sc sc' =>
    Sim.fix fun s1 _ ⟨hsc, hP⟩ => ?_
  subst hsc
  refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact hP)
  cases sc' with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false =>
    dsimp only
    refine Sim.bindM (R := BR) CP.mono ?_ fun pr pr' => Sim.fix fun s2 _ ⟨hpr, hP2⟩ => ?_
    · refine Sim.readL fun s0 hI0 hp0 => ?_
      have e : (X.isSortPi && Y.isSortPi) = skip2 s0 a b := by
        rw [isSortPi_kind, isSortPi_kind, hp0.1.kind hI0, hp0.2.1.kind hI0]; rfl
      rw [e]
      cases skip2 s0 a b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hisp a X).pre (by rintro s - rfl; exact hp0.1)
      · simp only [↓reduceIte]
        exact Sim.pure fun _ _ _ => rfl
    · subst hpr
      refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact hP2)
      cases pr' with
      | true => exact Sim.pure fun _ _ _ => rfl
      | false =>
        dsimp only
        refine Sim.bindM CP.mono ((hwc a X).pre fun s _ h => h.1) fun a₁ A₁ => ?_
        have hm : Mono fun s => VR s a₁ A₁ ∧ CP a b A X Y T s := fun s s' hI hle h =>
          ⟨h.1.mono hI.wf hle, CP.mono s s' hI hle h.2⟩
        refine Sim.bindM hm ((hwc b Y).pre fun s _ h => h.2.2.1) fun b₁ B₁ => ?_
        exact (hlz a₁ b₁ A A₁ B₁ T).pre fun s _ h => ⟨h.2.1, h.1, h.2.2.2.2⟩

/-- **`cv` on ids simulates L1's `convTS` step**: identity by injectivity of value ids, the
pair caches entry for entry, the main computation, the store (an untyped `false` does not
replace an entry). -/
theorem sim_cvShell (hsame : CvSim env tr same2 sameS) (hisp : PrfSim env tr isp2 ispS)
    (hwc : RedSim env tr wc2 wcS) (hlz : TCvSim env tr lz2 lzS) (a b : Nat) (A : Option Nat)
    (X Y : Val) (T : Option Val) :
    Sim env tr (CP a b A X Y T) (cvShell same2 isp2 wc2 lz2 a b A)
      (cvShellS (Policy.trace tr) sameS ispS wcS lzS X Y T) BR := by
  unfold cvShell cvShellS
  refine Sim.fix fun s0 hI0 hP0 => ?_
  obtain ⟨ha, hb, hA⟩ := hP0
  have hab : X = Y ↔ a = b := by
    rw [← ha.2, ← hb.2]; exact absV_eq_iff hI0.wf hI0.inj ha.1.2 hb.1.2
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (hab.mpr h)]; exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_right h, ite_eq_right (mt hab.mp h)]
  refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact ⟨ha, hb, hA⟩)
  refine Sim.bindM CP.mono (sim_getPos.pre fun s _ h => ⟨h.1, h.2.1⟩) fun p p' =>
    Sim.fix fun s1 hI1 ⟨hp, hP1⟩ => ?_
  rw [posHit_abs hI1.wf hI1.inj hp hP1.2.2]
  refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact hP1)
  cases posHit2 p A with
  | true => simp only [↓reduceIte]; exact Sim.pure fun _ _ _ => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Sim.bindM CP.mono (sim_getNeg.pre fun s _ h => ⟨h.1, h.2.1⟩) fun q q' =>
      Sim.fix fun s2 hI2 ⟨hq, hP2⟩ => ?_
    rw [negHit_abs hI2.wf hI2.inj hq hP2.2.2]
    have hqe : q'.isEmpty = q.isEmpty := by rw [hq.1]; cases q <;> rfl
    have hAe : T.isNone = A.isNone := by rw [← hP2.2.2.2]; cases A <;> rfl
    refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact hP2)
    cases negHit2 q A with
    | true => simp only [↓reduceIte]; exact Sim.pure fun _ _ _ => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Sim.bindM CP.mono (sim_cvMain hsame hisp hwc hlz a b A X Y T) fun r r' =>
        Sim.fix fun s3 _ ⟨hr, hP3⟩ => ?_
      subst hr
      rw [hqe, hAe]
      refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact hP3)
      refine Sim.bindM (R := fun _ _ _ => True) CP.mono ?_ fun _ _ =>
        Sim.pure fun _ _ _ => rfl
      cases r' with
      | true => exact sim_putPos
      | false =>
        dsimp only
        refine Sim.pick fun z => ?_
        cases (decide (z ≠ 0) || (A.isNone && !q.isEmpty)) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact sim_putNeg
        | true => simp only [↓reduceIte]; exact Sim.pure fun _ _ _ => trivial

end Shell

/-! ## The rules that are parameters, and the fuel knot of conversion -/

/-- **The rules of conversion that are not yet flat text.**  Each takes the fuel of its callees
and the conversion functions it calls; the walks of the machine it calls (reduction, inference)
are those of the level it is built for (`Parts.cva`). -/
structure CvArms where
  /-- `same_closure` (`14_cv.pk:79-140`): closure congruence, then the congruence at the
  recorded origins, under the in-progress guard. -/
  same : Nat → (Nat → Nat → K Bool) → Nat → Nat → K Bool
  /-- one round of `cv_lazy` (`14_cv.pk:453-530`) -/
  lazy : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → Option Nat → K Bool) →
    (Nat → Nat → K Bool) → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → K Bool) →
    (Nat → Nat → Nat → Nat → K Bool) → Nat → Nat → Option Nat → K Bool
  /-- the last rules of `cv_lazy` -/
  fin : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → K Bool) →
    (Nat → Nat → Nat → Nat → K Bool) → Nat → Nat → Option Nat → K Bool
  /-- `app_rule` -/
  app : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → Nat → Nat → K Bool) → Nat → Nat → K Bool
  /-- `cv_proj` -/
  proj : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → K Bool) →
    Nat → Nat → Nat → Nat → K Bool
  /-- `conv_u` (`14_cv.pk:169-195`) -/
  convU : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → K Bool) → Nat → Nat → K Bool

/-- A comparison of a field of two structures simulates L1's. -/
def PjSim (env : Env) (tr : Nat → Option Snap) (pj2 : Nat → Nat → Nat → Nat → K Bool)
    (pjS : Name → Nat → Val → Val → NM.M St Bool) : Prop :=
  ∀ sn i a b N X Y, Sim env tr (fun s => s.atoms.name sn = N ∧ VR s a X ∧ VR s b Y) (pj2 sn i a b)
    (pjS N i X Y) BR

/-- **The statements of the rules**, against the L1 text at the same fuel, for every callee
that simulates. -/
structure CvArms.OK (C : CvArms) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) :
    Prop where
  same : ∀ n cu2, CvSim env tr cu2 (convUS (Policy.trace tr) O env n) →
    CvSim env tr (C.same n cu2)
      (sameCS (inferS (Policy.trace tr) O env n) O.isProof (convUS (Policy.trace tr) O env n))
  lazy : ∀ n cv2 lz2 cu2 fin2 app2 pj2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    TCvSim env tr lz2 (lazyS (Policy.trace tr) O env n) →
    CvSim env tr cu2 (convUS (Policy.trace tr) O env n) →
    TCvSim env tr fin2 (finS (Policy.trace tr) O env n) →
    CvSim env tr app2 (appS (Policy.trace tr) O env n) →
    PjSim env tr pj2 (projS (Policy.trace tr) O env n) →
    TCvSim env tr (C.lazy n cv2 lz2 cu2 fin2 app2 pj2) (lazyS (Policy.trace tr) O env (n + 1))
  fin : ∀ n cv2 cu2 pj2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    CvSim env tr cu2 (convUS (Policy.trace tr) O env n) →
    PjSim env tr pj2 (projS (Policy.trace tr) O env n) →
    TCvSim env tr (C.fin n cv2 cu2 pj2) (finS (Policy.trace tr) O env (n + 1))
  app : ∀ n cv2 pj2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    PjSim env tr pj2 (projS (Policy.trace tr) O env n) →
    CvSim env tr (C.app n cv2 pj2) (appS (Policy.trace tr) O env (n + 1))
  proj : ∀ n cv2 app2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    CvSim env tr app2 (appS (Policy.trace tr) O env n) →
    PjSim env tr (C.proj n cv2 app2) (projS (Policy.trace tr) O env (n + 1))
  convU : ∀ n cv2 cu2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    CvSim env tr cu2 (convUS (Policy.trace tr) O env n) →
    CvSim env tr (C.convU n cv2 cu2) (convUS (Policy.trace tr) O env (n + 1))

section CvKnot
variable (isp2 : Nat → K Bool) (C : CvArms) (wc2 : Nat → Nat → K Nat)

mutual
/-- **`cv(a, b, ty)`**. -/
def convT2 : Nat → Nat → Nat → Option Nat → K Bool
  | 0, _, _, _ => K.fail .fuel
  | n + 1, a, b, A => cvShell (C.same n (convU2 n)) isp2 (wc2 n) (lazy2 n) a b A
/-- **`cv_lazy`**, one round per unit of fuel. -/
def lazy2 : Nat → Nat → Nat → Option Nat → K Bool
  | 0, _, _, _ => K.fail .fuel
  | n + 1, a, b, A => C.lazy n (convT2 n) (lazy2 n) (convU2 n) (finT2 n) (appT2 n) (projT2 n) a b A
/-- **The last rules of `cv_lazy`**. -/
def finT2 : Nat → Nat → Nat → Option Nat → K Bool
  | 0, _, _, _ => K.fail .fuel
  | n + 1, a, b, A => C.fin n (convT2 n) (convU2 n) (projT2 n) a b A
/-- **`app_rule`**. -/
def appT2 : Nat → Nat → Nat → K Bool
  | 0, _, _ => K.fail .fuel
  | n + 1, a, b => C.app n (convT2 n) (projT2 n) a b
/-- **`cv_proj`**. -/
def projT2 : Nat → Nat → Nat → Nat → Nat → K Bool
  | 0, _, _, _, _ => K.fail .fuel
  | n + 1, sn, i, a, b => C.proj n (convT2 n) (appT2 n) sn i a b
/-- **`conv_u`**. -/
def convU2 : Nat → Nat → Nat → K Bool
  | 0, _, _ => K.fail .fuel
  | n + 1, a, b => C.convU n (convT2 n) (convU2 n) a b
end

end CvKnot

/-- **The fuel knot of conversion simulates L1's**: at every fuel `cv`, `cv_lazy` and `conv_u`
on ids are `convTS`, `lazyS`, `convUS` under the trace policy, over a proof test that simulates
the oracle's, a cheap `whnf_core` that simulates L1's at every fuel, and rules with
`CvArms.OK`. -/
theorem knotCv_sim {isp2 : Nat → K Bool} {C : CvArms} {wc2 : Nat → Nat → K Nat}
    {O : OracleS St} (hisp : PrfSim env tr isp2 O.isProof) (hC : C.OK env tr O)
    (hwc : ∀ n, RedSim env tr (wc2 n) (whnfCoreS (Policy.trace tr) O env n true)) (n : Nat) :
    TCvSim env tr (convT2 isp2 C wc2 n) (convTS (Policy.trace tr) O env n) ∧
      TCvSim env tr (lazy2 isp2 C wc2 n) (lazyS (Policy.trace tr) O env n) ∧
      CvSim env tr (convU2 isp2 C wc2 n) (convUS (Policy.trace tr) O env n) ∧
      TCvSim env tr (finT2 isp2 C wc2 n) (finS (Policy.trace tr) O env n) ∧
      CvSim env tr (appT2 isp2 C wc2 n) (appS (Policy.trace tr) O env n) ∧
      PjSim env tr (projT2 isp2 C wc2 n) (projS (Policy.trace tr) O env n) := by
  induction n with
  | zero =>
    refine ⟨fun a b A X Y T => ?_, fun a b A X Y T => ?_, fun a b X Y => ?_,
      fun a b A X Y T => ?_, fun a b X Y => ?_, fun sn i a b N X Y => ?_⟩
    · rw [convT2]; exact Sim.fail
    · rw [lazy2]; exact Sim.fail
    · rw [convU2]; exact Sim.fail
    · rw [finT2]; exact Sim.fail
    · rw [appT2]; exact Sim.fail
    · rw [projT2]; exact Sim.fail
  | succ n ih =>
    obtain ⟨ihT, ihL, ihU, ihF, ihA, ihP⟩ := ih
    refine ⟨fun a b A X Y T => ?_, fun a b A X Y T => ?_, fun a b X Y => ?_,
      fun a b A X Y T => ?_, fun a b X Y => ?_, fun sn i a b N X Y => ?_⟩
    · rw [convT2, convTS_succ]
      exact sim_cvShell (hC.same n _ ihU) hisp (hwc n) ihL a b A X Y T
    · rw [lazy2]; exact hC.lazy n _ _ _ _ _ _ ihT ihL ihU ihF ihA ihP a b A X Y T
    · rw [convU2]; exact hC.convU n _ _ ihT ihU a b X Y
    · rw [finT2]; exact hC.fin n _ _ _ ihT ihU ihP a b A X Y T
    · rw [appT2]; exact hC.app n _ _ ihT ihP a b X Y
    · rw [projT2]; exact hC.proj n _ _ ihT ihA sn i a b N X Y

/-! ## The oracle of a level, and the tower -/

/-- **The flat image of L1's oracle** (`OracleS`): what the machine of one level calls from the
level below. -/
structure Orc6 where
  conv : Nat → Nat → K Bool
  /-- the full-grade check of a value against the DOMAIN of a `∀` row, given as the domain's
  node and the row's frame, in the program's order (`iota_certs`, `12_red.pk:633-635`): the
  value's type is inferred, then the domain is evaluated, then the two are compared -/
  check : Nat → Nat → Nat → Nat → K Bool
  inferIO : Nat → K Nat
  isProof : Nat → K Bool
  /-- `iota_case3`: the K flag, the id of the inductive type's name, the level list -/
  case3 : Bool → Nat → Nat → K Bool
  /-- `major_is_proof`: the recursor's name id, the major premise -/
  majorIsProof : Nat → Nat → K Bool

structure Orc6.OK (o : Orc6) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) : Prop where
  conv : CvSim env tr o.conv O.conv
  check : ∀ a w pd pb pf X ty fr dom, Covers ty fr.slots → NM.eval ty fr = some dom →
    Sim env tr (fun s => VR s a X ∧ piKids s w = some (pd, pb, pf) ∧ NR s pd ty ∧ FR s pf fr) (o.check a w pd pf) (O.check X dom) BR
  inferIO : IoSim env tr o.inferIO O.inferIO
  isProof : PrfSim env tr o.isProof O.isProof
  case3 : ∀ isK c ls N us,
    Sim env tr (fun s => s.atoms.name c = N ∧ ls < s.atoms.nls ∧ s.atoms.lvls ls = us)
      (o.case3 isK c ls) (O.case3 isK N us) BR
  majorIsProof : ∀ c v N X, Sim env tr (fun s => s.atoms.name c = N ∧ VR s v X)
    (o.majorIsProof c v) (O.majorIsProof N X) BR

/-- The oracle of level `0`: every call fails. -/
def Orc6.none : Orc6 where
  conv := fun _ _ => K.fail .fuel
  check := fun _ _ _ _ => K.fail .fuel
  inferIO := fun _ => K.fail .fuel
  isProof := fun _ => K.fail .fuel
  case3 := fun _ _ _ => K.fail .fuel
  majorIsProof := fun _ _ => K.fail .fuel

theorem Orc6.none_ok (O : OracleS St) : Orc6.none.OK env tr O where
  conv := fun _ _ _ _ => Sim.fail
  check := fun _ _ _ _ _ _ _ _ _ _ _ => Sim.fail
  inferIO := fun _ _ => Sim.fail
  isProof := fun _ _ => Sim.fail
  case3 := fun _ _ _ _ _ => Sim.fail
  majorIsProof := fun _ _ _ _ => Sim.fail

/-- **Everything of the flat machine that is still a parameter**, as functions of the oracle of
the level below: ι and the literal projections (`Sub`), the four arms of inference (`Arms`), the
three rules of conversion (`CvArms`), and three fields of the oracle (`is_proof` with its
readers and the memo `prf`; `iota_case3`; `major_is_proof`), each at a fuel. -/
structure Parts where
  sub : Orc6 → Sub
  arms : Orc6 → Arms
  cva : Orc6 → CvArms
  isProof : Orc6 → Nat → Nat → K Bool
  case3 : Orc6 → Nat → Bool → Nat → Nat → K Bool
  majorIsProof : Orc6 → Nat → Nat → Nat → K Bool

/-- **The statements of the parameters**: over any oracle that simulates an L1 oracle `O`, each
part simulates the L1 text over `O`.  The later parts may use the earlier ones (their proofs
call the knots of reduction and inference of the same level). -/
structure Parts.OK (P : Parts) (env : Env) (tr : Nat → Option Snap) : Prop where
  sub : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O
  arms : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O
  cva : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O →
    (P.cva o).OK env tr O
  isProof : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O → ∀ n,
    PrfSim env tr (P.isProof o n) (isProofS (Policy.trace tr) O env n)
  case3 : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → ∀ n isK c ls N us,
    Sim env tr (fun s => s.atoms.name c = N ∧ ls < s.atoms.nls ∧ s.atoms.lvls ls = us)
      (P.case3 o n isK c ls) (case3S env (whnfS (Policy.trace tr) O env n) isK N us) BR
  majorIsProof : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O →
    ∀ n c v N X, Sim env tr (fun s => s.atoms.name c = N ∧ VR s v X)
      (P.majorIsProof o n c v) (majorIsProofS (Policy.trace tr) O env n N X) BR

section Tower
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (P : Parts) (k : Nat)

/-- The oracle of inference at a level: the conversion of the level below, the reductions of
this level. -/
noncomputable def orcOf (o : Orc6) : Orc2 := orc2 ops io li (P.sub o) k o.conv

/-- **`cv`** of the machine over the oracle `o`, at a fuel. -/
noncomputable def convOf (o : Orc6) : Nat → Nat → Nat → Option Nat → K Bool :=
  convT2 o.isProof (P.cva o) fun n => whnfCore2 ops (steps ops io li (P.sub o) k) n true

/-- The full-grade check of a value against the domain of a `∀` row `w` (node `pd` under frame
`pf`): infer, then evaluate the domain, then compare (`checkValS` at the domain's value; the
order is the program's, `12_red.pk:633-635`: `infer_val_full`, `pi_dom`, `check_ty_o`). -/
noncomputable def checkVal2 (o : Orc6) (n a w pd pf : Nat) : K Bool :=
  (inferP2 ops lo (leaf2 ops lo) (orcOf ops io li P k o) (P.arms o) k n a >>= fun p =>
      pure p.1) >>= fun Ta =>
    K.lift (domM ops k (.val w) pd pf) >>= fun A =>
      check2 ops lo (leaf2 ops lo) (orcOf ops io li P k o) (P.arms o) k (n + 1) Ta A

/-- **The oracle one level up** (`stepOracleS`): every field is a knot of the flat machine over
the oracle `o`, at fuel `n`. -/
noncomputable def step2 (o : Orc6) (n : Nat) : Orc6 where
  conv := fun a b => convOf ops io li P k o n a b none
  check := checkVal2 ops io li lo P k o n
  inferIO := inferIO2 ops lo (leaf2 ops lo) (orcOf ops io li P k o) (P.arms o) k n
  isProof := P.isProof o n
  case3 := P.case3 o n
  majorIsProof := P.majorIsProof o n

/-- **The oracle of the flat machine at level `j`** (`machineOracleS`). -/
noncomputable def orcAt2 : Nat → Orc6
  | 0 => Orc6.none
  | j + 1 => step2 ops io li lo P k (orcAt2 j) j

end Tower

section TowerOK
variable {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {P : Parts} {k : Nat}

/-- One level: over an oracle that simulates `O`, the oracle one level up simulates
`stepOracleS` over `O` with the conversion `convS`. -/
theorem step2_ok (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hP : P.OK env tr) {o : Orc6} {O : OracleS St} (ho : o.OK env tr O) (n : Nat) :
    (step2 ops io li lo P k o n).OK env tr
      (stepOracleS (Policy.trace tr) O env (convS (Policy.trace tr) O env n) n) := by
  have hSb := hP.sub o O ho
  have hA := hP.arms o O ho hSb
  have hO2 : (orcOf ops io li P k o).OK env tr O := orc2_ok hops hk hio hli hSb k ho.conv
  have hlf := leaf2_ok (env := env) (tr := tr) hops hk hlo
  refine ⟨fun a b X Y => ?_, fun a w pd pb pf X ty fr dom hcv hdom => ?_, ?_,
    hP.isProof o O ho hSb hA n, hP.case3 o O ho hSb n, hP.majorIsProof o O ho hSb hA n⟩
  · exact ((knotCv_sim ho.isProof (hP.cva o O ho hSb hA)
      (fun m => ((knot_simF' hops hk hio hli hSb k m).2.1 true).red) n).1 a b none X Y none).pre
        fun s _ h => ⟨h.1, h.2, OTR.none⟩
  · show Sim env tr _ (checkVal2 ops io li lo P k o n a w pd pf)
      (checkValS (Policy.trace tr) O env n X dom) _
    unfold checkVal2 checkValS inferS dropOg
    have hm : Mono fun s => VR s a X ∧ piKids s w = some (pd, pb, pf) ∧ NR s pd ty ∧ FR s pf fr := fun s s' hI hle h =>
      ⟨h.1.mono hI.wf hle, piKids_le hle h.2.1, h.2.2.1.mono hI.wf hle, h.2.2.2.mono hI.wf hle⟩
    refine Sim.bindM (R := fun s Ta Tx => TR s Ta Tx) hm ?_ fun Ta Tx => ?_
    · refine Sim.bind (((knot2_sim hops hk hlo hlf hO2 hA n).1 a X).pre fun s _ h => h.1)
        fun p p' => Sim.pure fun s _ hp => hp.1.1
    · refine Sim.fix fun s0 hI0 ⟨hT, _, hkd, hnd, hf⟩ => ?_
      refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcv hdom).pre (by
        rintro s - rfl; exact ⟨hkd, hnd, hf⟩)) fun A s1 hI1 hle1 hA1 => ?_
      exact ((knot2_sim hops hk hlo hlf hO2 hA (n + 1)).2.2 Ta A X Tx dom).pre (by
        rintro s - rfl; exact ⟨hT.mono hI0.wf hle1, hA1⟩)
  · exact (knotIO_sim hops hk hlo hlf hO2 hA n).1

/-- **The tower: the flat oracle of every level simulates L1's machine oracle of that level.**
This is how the knot of conversion and the knot of inference are tied: by induction on the
level, as `oracleAtS_sound` ties them in L1. -/
theorem tower_ok (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hP : P.OK env tr) : ∀ j : Nat,
    (orcAt2 ops io li lo P k j).OK env tr (machineOracleS (Policy.trace tr) env j)
  | 0 => Orc6.none_ok _
  | j + 1 => step2_ok hops hk hio hli hlo hP (tower_ok hops hk hio hli hlo hP j) j

/-- **The knot of inference of the flat machine at level `j`**, with the conversion of the
tower: `knot2_flat` without the hypothesis `CvSim`.  What it still assumes: the services and
`Parts.OK`. -/
theorem knot2_tower (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK)
    (hlo : lo.OK) (hP : P.OK env tr) (j n : Nat) :
    InfNSim env tr
        (infer2 ops lo (leaf2 ops lo) (orcOf ops io li P k (orcAt2 ops io li lo P k j))
          (P.arms (orcAt2 ops io li lo P k j)) k n)
        (inferNS (Policy.trace tr) (machineOracleS (Policy.trace tr) env j) env n) ∧
      ChkSim env tr
        (check2 ops lo (leaf2 ops lo) (orcOf ops io li P k (orcAt2 ops io li lo P k j))
          (P.arms (orcAt2 ops io li lo P k j)) k n)
        (checkS (Policy.trace tr) (machineOracleS (Policy.trace tr) env j) env n) := by
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hP j
  have hSb := hP.sub _ _ ho
  exact knot2_flat hops hk hio hli hlo hSb ho.conv (hP.arms _ _ ho hSb) k n

/-- **Conversion of the flat machine at level `j`** simulates L1's `convTS` over the machine
oracle of that level, at every fuel. -/
theorem conv_tower (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK)
    (hlo : lo.OK) (hP : P.OK env tr) (j n : Nat) :
    TCvSim env tr (convOf ops io li P k (orcAt2 ops io li lo P k j) n)
      (convTS (Policy.trace tr) (machineOracleS (Policy.trace tr) env j) env n) := by
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hP j
  have hSb := hP.sub _ _ ho
  exact (knotCv_sim ho.isProof (hP.cva _ _ ho hSb (hP.arms _ _ ho hSb))
    (fun m => ((knot_simF' hops hk hio hli hSb k m).2.1 true).red) n).1

end TowerOK

end

end NM.L2

#print axioms NM.L2.sim_cvShell
#print axioms NM.L2.knotCv_sim
#print axioms NM.L2.tower_ok
#print axioms NM.L2.knot2_tower
#print axioms NM.L2.conv_tower
