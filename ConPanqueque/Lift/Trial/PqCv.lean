import ConPanqueque.Lift.Trial.PqTm
import ConPanqueque.Lift.Trial.PinAx

/-!
# Trial: a quotient record against its pin

**`hit_at_wp`**, **`lifted_wp`**, **`stored_lifted_wp`**, **`has_wp`**: the answers of `pq_hit_at`, `pq_lifted`, `pq_stored_lifted` and `pn_has`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (Atoms NEnt absN kindOf)

variable {σ : Type}

/-! ### con-leche's side -/

/-- `cv` is the pin `p` at its own names. -/
def AtPin (p cv : ConstantVal) : Prop := cv.levelParams.length = p.levelParams.length ∧ cv.name = p.name ∧ cv.type = p.type.instantiateLevelParams p.levelParams (cv.levelParams.map Level.param)

theorem AtPin.eq {p cv : ConstantVal} (h : AtPin p cv) : cv = p.atLps cv.levelParams := by
  obtain ⟨n, l, t⟩ := cv
  obtain ⟨-, h1, h2⟩ := h
  simp only at h1 h2
  unfold ConstantVal.atLps
  rw [h1, h2]

theorem beqP_refl (a : ConstantVal) : a.beqP a = true := by
  simp only [ConstantVal.beqP, Bool.and_eq_true, beq_iff_eq, and_self]

theorem nameNodup_of : ∀ {l : List Name}, l.Nodup → Name.nodup l = true
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp only [Name.nodup, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.2 fun c => h1 (List.contains_iff_mem.1 c), nameNodup_of h2⟩

theorem hitAt_of {pin : ConstantInfo} {cv : ConstantVal} (hn : cv.levelParams.Nodup) (h : AtPin pin.toConstantVal cv) : quotPinHitAt pin cv = true := by
  unfold quotPinHitAt
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨nameNodup_of hn, by rw [h.1]; exact beq_self_eq_true _⟩, ?_⟩
  rw [← h.eq]; exact beqP_refl _

theorem atPin_of {pin : ConstantInfo} {cv : ConstantVal} (h : quotPinHitAt pin cv = true) : AtPin pin.toConstantVal cv := by
  unfold quotPinHitAt at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have e := ConstantVal.eq_of_beqP h.2
  exact ⟨eq_of_beq h.1.2, by rw [e]; rfl, congrArg ConstantVal.type e⟩

theorem max_ne : ∀ {a : Level} (l : Level), l ≠ .max a l := fun {a} l h => by
  have := congrArg sizeOf h
  simp only [Level.max.sizeOf_spec] at this
  omega

/-- The level of a first argument, of the result of `Quot`'s type and of the equation of `Quot.sound`. -/
def lvA : Expr → Level
  | .forallE (.sort l) _ => l
  | _ => .zero
def lvQ : Expr → Level
  | .forallE _ (.forallE _ (.sort l)) => l
  | _ => .zero
def lvS : Expr → Level
  | .forallE _ (.forallE _ (.forallE _ (.forallE _ (.forallE _ (.app (.app (.app (.const _ (l :: _)) _) _) _))))) => l
  | _ => .zero

/-- **No type is an instance of both forms** of `Quot`. -/
theorem quot_one {ks ks' : List Name} {us us' : List Level} (h : (quotAOf true).toConstantVal.type.instantiateLevelParams ks us = quotA.toConstantVal.type.instantiateLevelParams ks' us') : False := by
  have h1 : Level.subst ks us BasisDSL.u = Level.subst ks' us' BasisDSL.u := congrArg lvA h
  have h2 : Level.max (.succ .zero) (Level.subst ks us BasisDSL.u) = Level.subst ks' us' BasisDSL.u := congrArg lvQ h
  exact max_ne _ (h1.trans h2.symm)

/-- … nor of `Quot.sound`. -/
theorem sound_one {ks ks' : List Name} {us us' : List Level} (h : (quotSoundAOf true).toConstantVal.type.instantiateLevelParams ks us = quotSoundA.toConstantVal.type.instantiateLevelParams ks' us') : False := by
  have h1 : Level.subst ks us BasisDSL.u = Level.subst ks' us' BasisDSL.u := congrArg lvA h
  have h2 : Level.max (.succ .zero) (Level.subst ks us BasisDSL.u) = Level.subst ks' us' BasisDSL.u := congrArg lvS h
  exact max_ne _ (h1.trans h2.symm)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {ns : Array NEnt} {I : IdMap} {nn nnm : Nat} {nl : Nat → List Name → Prop} {s : St σ} {env : Env} {B : Nat}

/-- What the comparisons at other names read, beyond `PxCtx`. -/
structure PqCtx (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn B : Nat) : Prop where
  rep : Reps C m A
  par : ParC C m A B
  den : ∀ n, n < nn → Den C m A B (I.N n) (absN A ns n)

/-- A list of names as `pq_tm` reads it. -/
theorem nml_ids {m : W → W} {q : Nat} {ps : List Name} (h : NmL C m A q ps) (hne : ps ≠ []) : ∃ (o : Nat) (ys : List Nat), ld32 C m (91268055040 + nw q <<< (4 : Nat)) = some (nw o) ∧
    IdA C m (92341796864 + nw o <<< (2 : Nat)) (ys.map nw) ∧ (∀ y ∈ ys, y < 2 ^ 28) ∧ ps = ys.map A.name := by
  obtain ⟨-, ⟨-, e⟩ | ⟨-, k, k1, k2, -, k4, k5⟩⟩ := h
  · exact absurd e hne
  refine ⟨k.off, k.l, k1.w0, ⟨?_, fun i hi => ?_⟩, k4, k5⟩
  · rw [List.length_map, BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (92341796864 : W).toNat = 92341796864 from rfl]; omega
  · rw [List.length_map] at hi
    have := (k1.el i _ (List.getElem?_eq_getElem hi)).1
    rw [List.getElem_map, ← this]
    refine congrArg (ld32 C m) ?_
    show 92341796864 + nw k.off <<< (2 : Nat) + nw i <<< (2 : Nat) = 92341796864 + nw (k.off + i) <<< (2 : Nat)
    unfold nw; bv_omega

/-- **The type of a constant against a pinned type**, at the names of a list. -/
theorem pin_tm_wp (hctx : CtxOK C Nm.prog Nm.exns) (h : PxCtx C s.mem A ns I nn nnm nl env) (hq : PqCtx C s.mem A ns I nn B) {k : W} {p : ConstantVal} (hr : (300647841792 + k <<< (4 : Nat), p) ∈ cvPins) (hne : p.levelParams ≠ [])
    {lpp : W} {xs : List Nat} (hL : IdA C s.mem lpp (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 28) (hlen : p.levelParams.length = xs.length) {tn : Nat} (ht : tn < nn) :
    ∃ t q o, ld32 C s.mem (300647841792 + k <<< (4 : Nat) + 8) = some t ∧ ld32 C s.mem (300647841792 + k <<< (4 : Nat) + 4) = some q ∧ ld32 C s.mem (91268055040 + q <<< (4 : Nat)) = some o ∧
      ∀ s1 : St σ, s1.mem = s.mem → wp (Nm.l_pq_tm C (I.N tn) t lpp (92341796864 + o <<< (2 : Nat)) (nw xs.length))
        (PureP s1 fun r => r ≠ 0 → absN A ns tn = p.type.instantiateLevelParams p.levelParams ((xs.map A.name).map Level.param)) X s1 := by
  obtain ⟨-, ⟨q, q1, q2, q3⟩, ⟨t, t1, t2, t3⟩, -⟩ := h.pin.row _ _ hr
  obtain ⟨o, ys, o1, o2, o3, o4⟩ := nml_ids (h.nml _ _ q3) hne
  refine ⟨I.N t, nw q, nw o, t2, q1, o1, fun s1 e1 => ?_⟩
  have hy : ys.length = xs.length := by rw [← hlen, o4, List.length_map]
  refine (pq_tm_wp hctx (m0 := s.mem) (A := A) (B := B) (xs := xs) (ys := ys) ⟨hq.rep, hL, o2, hy, hxs, o3⟩ hq.par _ _ _ (Nat.le_refl _) (hq.den t t1) _ _ s1 e1 (hq.den tn ht)).imp (fun r s2 ⟨a1, a2, a3⟩ => ⟨a1, a2, fun c => ?_⟩) fun _ _ _ x => x
  rw [a3 c, t3, o4]

theorem Fd_pq_hit_at (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [112, 113, 95, 104, 105, 116, 95, 97, 116]) [a, b, c, d, e] = Nm.l_pq_hit_at C a b c d e := by unfold Fd; rw [Nm.F_pq_hit_at h]; rfl
theorem Fd_pq_lifted (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [112, 113, 95, 108, 105, 102, 116, 101, 100]) [a, b, c, d, e] = Nm.l_pq_lifted C a b c d e := by unfold Fd; rw [Nm.F_pq_lifted h]; rfl
theorem Fd_pq_stored (h : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [112, 113, 95, 115, 116, 111, 114, 101, 100, 95, 108, 105, 102, 116, 101, 100]) [] = Nm.l_pq_stored_lifted C := by unfold Fd; rw [Nm.F_pq_stored_lifted h]; rfl

/-- The record: its name, its parameters, its type. -/
structure PqRec (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (nn : Nat) (cv : ConstantVal) (c tn : Nat) (lpp : W) (xs : List Nat) : Prop where
  c27 : c < 2 ^ 27
  ids : IdA C m lpp (xs.map nw)
  xb : ∀ x ∈ xs, x < 2 ^ 28
  t : tn < nn
  cv : cv = ⟨A.name c, xs.map A.name, absN A ns tn⟩

/-- **`pq_hit_at`.** -/
theorem hit_at_wp (hctx : CtxOK C Nm.prog Nm.exns) (h : PxCtx C s.mem A ns I nn nnm nl env) (hq : PqCtx C s.mem A ns I nn B) {k : W} {p cv : ConstantVal} (hr : (300647841792 + k <<< (4 : Nat), p) ∈ cvPins) (hne : p.levelParams ≠ [])
    (hpl : p.levelParams.length < 2 ^ 32) {c tn : Nat} {lpp : W} {xs : List Nat} (hR : PqRec C s.mem A ns nn cv c tn lpp xs) {s1 : St σ} (e1 : s1.mem = s.mem) :
    wp (Nm.l_pq_hit_at C k (nw c) lpp (nw xs.length) (I.N tn)) (PureP s1 fun r => r ≠ 0 → AtPin p cv) X s1 := by
  obtain ⟨⟨i, i1, i2, i3⟩, -, -, g⟩ := h.pin.row _ _ hr
  have hbd := h.bd
  have hx := hR.ids.1
  rw [List.length_map] at hx
  have hc := hR.c27
  dsimp only [Nm.l_pq_hit_at, Nm.s_pq_hit_at]
  refine wp_ev (a := nw p.levelParams.length) (by rw [e1]; exact g) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g1 => wp_ev (a := nw i) (by rw [e1]; exact i2) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g2 => ?_))
  have g1 : xs.length = p.levelParams.length := by have := congrArg BitVec.toNat (Classical.byContradiction g1); rwa [nw64' (by omega), nw64' (by omega)] at this
  have g2 : c = i := nw_inj (by omega) (by omega) (Classical.byContradiction g2)
  obtain ⟨t, q, o, t1, q1, o1, hw⟩ := pin_tm_wp (X := X) hctx h hq hr hne hR.ids hR.xb g1.symm hR.t
  refine wp_ev (a := t) (by rw [e1]; exact t1) (wp_ev (a := q) (by rw [e1]; exact q1) (wp_ev (a := o) (by rw [e1]; exact o1) (wp_retS ?_)))
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
  rw [Fd_pq_tm hctx]
  refine wp_call ((hw s1.dec e1).imp (fun r s2 ⟨a1, a2, a3⟩ => wp_pure ⟨a1, a2, fun c => ?_⟩) fun _ _ _ x => wp_throw x)
  rw [hR.cv]
  exact ⟨by rw [List.length_map]; exact g1, by rw [g2]; exact i3, a3 c⟩

/-- The pins of the quotient. -/
def qPin : Nat → ConstantInfo
  | 0 => quotA | 1 => quotMkA | 2 => quotLiftA | 3 => quotIndA | 4 => quotSoundA | 5 => quotAOf true | _ => quotSoundAOf true

theorem qPin_mem : ∀ k, k ≤ 6 → (300647841792 + nw k <<< (4 : Nat), (qPin k).toConstantVal) ∈ cvPins ∧ (qPin k).toConstantVal.levelParams ≠ [] ∧ (qPin k).toConstantVal.levelParams.length < 2 ^ 32 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [cvPins, qPin, nw], by simp [qPin, quotA, quotAOf, quotMkA, quotLiftA, quotIndA, quotSoundA, quotSoundAOf, ConstantInfo.toConstantVal], by simp [qPin, quotA, quotAOf, quotMkA, quotLiftA, quotIndA, quotSoundA, quotSoundAOf, ConstantInfo.toConstantVal]⟩

/-- **`pq_lifted`.** -/
theorem lifted_wp (hctx : CtxOK C Nm.prog Nm.exns) (h : PxCtx C s.mem A ns I nn nnm nl env) (hq : PqCtx C s.mem A ns I nn B) {k : Nat} (hk : k ≤ 4) {cv : ConstantVal} {c tn : Nat} {lpp : W} {xs : List Nat}
    (hR : PqRec C s.mem A ns nn cv c tn lpp xs) {s1 : St σ} (e1 : s1.mem = s.mem) :
    wp (Nm.l_pq_lifted C (nw k) (nw c) lpp (nw xs.length) (I.N tn)) (PureP s1 fun r => r ≠ 0 → (k = 0 ∧ AtPin (quotAOf true).toConstantVal cv) ∨ (k = 4 ∧ AtPin (quotSoundAOf true).toConstantVal cv)) X s1 := by
  dsimp only [Nm.l_pq_lifted, Nm.s_pq_lifted]
  refine wp_ite (fun g => wp_retS ?_) fun g => wp_ite (fun g => wp_retS ?_) fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩
  · show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
    rw [Fd_pq_hit_at hctx]
    obtain ⟨p1, p2, p3⟩ := qPin_mem 5 (by decide)
    exact wp_call ((hit_at_wp hctx h hq (k := 5) p1 p2 p3 hR (s1 := s1.dec) e1).imp (fun r s2 ⟨a1, a2, a3⟩ => wp_pure ⟨a1, a2, fun c => .inl ⟨nw_inj (by omega) (by decide) g, a3 c⟩⟩) fun _ _ _ x => wp_throw x)
  · show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
    rw [Fd_pq_hit_at hctx]
    obtain ⟨p1, p2, p3⟩ := qPin_mem 6 (by decide)
    exact wp_call ((hit_at_wp hctx h hq (k := 6) p1 p2 p3 hR (s1 := s1.dec) e1).imp (fun r s2 ⟨a1, a2, a3⟩ => wp_pure ⟨a1, a2, fun c => .inr ⟨nw_inj (by omega) (by decide) g, a3 c⟩⟩) fun _ _ _ x => wp_throw x)

/-- **`pn_has`.** -/
theorem has_wp (h : PxCtx C s.mem A ns I nn nnm nl env) {a : W} {n : Name} (ha : (a, n) ∈ pinCells) {s1 : St σ} (e1 : s1.mem = s.mem) :
    wp (Nm.l_pn_has C a) (PureP s1 fun r => r = if (env.find? n).isSome then 1 else 0) X s1 := by
  obtain ⟨i, i1, i2, i3⟩ := h.pin.cell _ _ ha
  obtain ⟨w, w1, w2, -⟩ := h.view i (by have := h.bd; omega)
  dsimp only [Nm.l_pn_has, Nm.s_pn_has]
  refine wp_ev (a := nw i) (by rw [e1]; exact i2) (wp_ev (a := w) (by rw [e1]; exact w1) (wp_ev (a := nw (kindOf (env.find? (A.name i)))) (by rw [e1]; exact w2) (wp_pure ⟨rfl, rfl, ?_⟩)))
  rw [i3]
  cases env.find? n with
  | none => rfl
  | some ci => cases ci <;> rfl

/-- `Quot` is stored in the form `l`. -/
def StoredQ (env : Env) (l : Bool) : Prop := ∃ ci, env.find? quotName = some ci ∧ ci.toConstantVal.levelParams.length = 1 ∧
  ci.toConstantVal.type = (quotAOf l).toConstantVal.type.instantiateLevelParams (quotAOf l).toConstantVal.levelParams (ci.toConstantVal.levelParams.map Level.param)

theorem StoredQ.is {l : Bool} (h : StoredQ env l) : quotStoredLifted env.find? = l := by
  obtain ⟨ci, h1, -, h3⟩ := h
  unfold quotStoredLifted
  rw [h1]
  dsimp only
  have hn : ci.toConstantVal.name = quotName := Env.find?_name h1
  cases l with
  | true =>
    have e : ci.toConstantVal = (quotAOf true).toConstantVal.atLps ci.toConstantVal.levelParams := by
      generalize ci.toConstantVal = cv at h3 hn ⊢
      obtain ⟨n, l, t⟩ := cv
      simp only at h3
      unfold ConstantVal.atLps; rw [h3]; exact congrArg (ConstantVal.mk · l _) hn
    rw [← e]; exact beqP_refl _
  | false =>
    refine Bool.eq_false_iff.2 fun e => ?_
    have e := congrArg ConstantVal.type (ConstantVal.eq_of_beqP e)
    exact quot_one (e.symm.trans h3)

set_option maxRecDepth 8000 in
/-- **`pq_stored_lifted`.** -/
theorem stored_lifted_wp (hctx : CtxOK C Nm.prog Nm.exns) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : PxCtx C s.mem A ns I nn nnm nl env) (hq : PqCtx C s.mem A ns I nn B) {s1 : St σ} (e1 : s1.mem = s.mem) :
    wp (Nm.l_pq_stored_lifted C) (PureP s1 fun r => StoredQ env (decide (r ≠ 0))) X s1 := by
  obtain ⟨i, i1, i2, i3⟩ := h.pin.cell 68719483624 quotName (by simp [pinCells])
  obtain ⟨w, w1, w2, w3⟩ := h.view i (by have := h.bd; omega)
  rw [i3] at w2 w3
  dsimp only [Nm.l_pq_stored_lifted, Nm.s_pq_stored_lifted]
  refine wp_ev (a := nw i) (by rw [e1]; exact i2) (wp_ev (a := w) (by rw [e1]; exact w1) (wp_ev (a := nw (kindOf (env.find? quotName))) (by rw [e1]; exact w2) (wp_ite (fun _ => wp_throw (hE _ _)) fun k0 => ?_)))
  obtain ⟨ci, hci⟩ : ∃ ci, env.find? quotName = some ci := by
    cases e : env.find? quotName with
    | none => rw [e] at k0; exact absurd rfl k0
    | some ci => exact ⟨ci, rfl⟩
  have R := w3 ci hci
  obtain ⟨l, l1, l2, l3⟩ := R.lps
  obtain ⟨tn, t1, t2, t3⟩ := R.ty
  obtain ⟨n1, n2⟩ := R.nlps
  refine wp_ev (a := w) (by rw [e1]; exact w1) (wp_ev (a := nw ci.toConstantVal.levelParams.length) (by rw [e1]; exact n1) (wp_ite (fun _ => wp_throw (hE _ _)) fun g1 => ?_))
  have g1 : ci.toConstantVal.levelParams.length = 1 := nw_inj (by omega) (by decide) (Classical.byContradiction g1)
  obtain ⟨o, xs, o1, o2, o3, o4⟩ := nml_ids (h.nml _ _ l3) (fun c => by rw [c] at g1; exact absurd g1 (by decide))
  have hx : xs.length = 1 := by rw [o4, List.length_map] at g1; exact g1
  obtain ⟨p1, p2, p3⟩ := qPin_mem 5 (by decide)
  obtain ⟨p1', p2', p3'⟩ := qPin_mem 0 (by decide)
  obtain ⟨t, q, o', a1, a2, a3, hw⟩ := pin_tm_wp (X := X) hctx h hq (k := 5) p1 p2 o2 o3 (by rw [hx]; rfl) t1
  obtain ⟨t', q', o'', b1, b2, b3, hw'⟩ := pin_tm_wp (X := X) hctx h hq (k := 0) p1' p2' o2 o3 (by rw [hx]; rfl) t1
  rw [hx] at hw hw'
  refine wp_ev (a := w) (by rw [e1]; exact w1) (wp_ev (a := nw l) (by rw [e1]; exact l1) (wp_ev (a := nw o) (by rw [e1]; exact o1) (wp_ev (a := w) (by rw [e1]; exact w1) (wp_ev (a := I.N tn) (by rw [e1]; exact t2)
    (wp_ev (a := t) (by rw [e1]; exact a1) (wp_ev (a := q) (by rw [e1]; exact a2) (wp_ev (a := o') (by rw [e1]; exact a3) (wp_retS ?_))))))))
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
  rw [Fd_pq_tm hctx]
  refine wp_call ((hw s1.dec e1).imp (fun r s2 ⟨m2, f2, hr⟩ => ?_) fun _ _ _ x => wp_throw x)
  have m2 : s2.mem = s1.mem := m2
  have f2 : s2.ffi = s1.ffi := f2
  have e2 : s2.mem = s.mem := m2.trans e1
  refine wp_ite (fun _ => ?_) fun r0 => wp_pure ⟨m2, f2, ci, hci, g1, ?_⟩
  · refine wp_ev (a := w) (by rw [e2]; exact w1) (wp_ev (a := I.N tn) (by rw [e2]; exact t2) (wp_ev (a := t') (by rw [e2]; exact b1) (wp_ev (a := q') (by rw [e2]; exact b2) (wp_ev (a := o'') (by rw [e2]; exact b3) (wp_popS (wp_seqS ?_))))))
    show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
    rw [Fd_pq_tm hctx]
    refine wp_call ((hw' s2.dec e2).imp (fun r' s3 ⟨m3, f3, hr'⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
    refine wp_ite (fun _ => wp_throw (hE _ _)) fun r1 => wp_pure ⟨m3.trans m2, f3.trans f2, ci, hci, g1, ?_⟩
    rw [o4, ← t3]; exact hr' r1
  · rw [o4, ← t3]; exact hr r0
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.lifted_wp
#print axioms ConPanqueque.Lift.Front.has_wp
#print axioms ConPanqueque.Lift.Front.stored_lifted_wp
