import ConPanqueque.Lift.Trial.EvalForce
import ConPanqueque.Lift.Trial.EvalOrg

/-!
# Trial: `eval_app2` and `eval_app1`

The memo of strict applications (the frame's own cell, then the table), the strictness test on the head node, `force_app`
or a thunk, and the write to the memo.  `App2` is the model's part of `eval` after the frame is trimmed.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair slot4 slot4_toNat slot4_succ Memo look memo_row_val Fld optW pair_lo)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell NEnt AtomOps Atoms absN absF absV mkApp2 strictHead2 evPut frLookup orgW)

variable {σ : Type}

theorem Fd_force_app {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [102, 111, 114, 99, 101, 95, 97, 112, 112]) [a0, a1] = Nm.l_force_app C a0 a1 := by
  unfold Fd; rw [Nm.F_force_app h]; rfl
theorem Fd_eval_app2 {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 95, 97, 112, 112, 50]) [a0, a1] = Nm.l_eval_app2 C a0 a1 := by
  unfold Fd; rw [Nm.F_eval_app2 h]; rfl
theorem Fd_eval_app1 {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 95, 97, 112, 112, 49]) [a0, a1] = Nm.l_eval_app1 C a0 a1 := by
  unfold Fd; rw [Nm.F_eval_app1 h]; rfl

/-- `eval` of the application `n` in its trimmed frame `f`. -/
def App2 (ops : AtomOps) (wr : Bool) (n f : Nat) (fs : NM.L2.State) (v : Nat) (fs' : NM.L2.State) : Prop :=
  ∃ e a x hd, fs.nodes[n]? = some e ∧ e.row = .app a x hd ∧
    ((strictHead2 fs hd f = true ∧ ((NM.assoc (f, n) fs.c.ev = some v ∧ fs' = orgW wr f n v fs) ∨
        (NM.assoc (f, n) fs.c.ev = none ∧ ∃ fs3, Forces ops wr n f fs v fs3 ∧ fs' = orgW wr f n v (evPut f n v fs3)))) ∨
      (strictHead2 fs hd f = false ∧ NM.L2.internV (.thunk n f) fs = .ok (v, fs')))

theorem App2.evals {ops : AtomOps} {wr : Bool} {n env f v : Nat} {fs fs1 fs' : NM.L2.State} (h : App2 ops wr n f fs1 v fs')
    (hf : NM.L2.frFor env n fs = .ok (f, fs1)) (hno : fs1.nodes = fs.nodes) : Evals ops wr n env fs v fs' := by
  obtain ⟨e, a, x, hd, hn, hr, h⟩ := h
  rw [hno] at hn
  rcases h with ⟨hs, ⟨h1, rfl⟩ | ⟨h1, fs3, ⟨K, hK⟩, rfl⟩⟩ | ⟨hs, h1⟩
  · refine Evals.step 0 fun k _ => ?_
    rw [NM.L2.eval]
    simp only [hn, hr]
    refine NM.L2.ebind_ok.mpr ⟨_, hf, ?_⟩
    simp only [hs, h1, ↓reduceIte]
    rfl
  · refine Evals.step K fun k hk => ?_
    obtain ⟨p, s2, q1, q2⟩ := hK k hk
    rw [NM.L2.eval]
    simp only [hn, hr]
    refine NM.L2.ebind_ok.mpr ⟨_, hf, ?_⟩
    simp only [hs, h1, ↓reduceIte]
    exact NM.L2.ebind_ok.mpr ⟨_, q1, NM.L2.ebind_ok.mpr ⟨_, q2, rfl⟩⟩
  · refine Evals.step 0 fun k _ => ?_
    rw [NM.L2.eval]
    simp only [hn, hr]
    refine NM.L2.ebind_ok.mpr ⟨_, hf, ?_⟩
    simp only [hs]
    exact h1

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {I : IdMap} {fs : NM.L2.State}

theorem EvM.V_ne {m : W → W} {φ : HolFfiState σ} (h : EvM L cells nn ty b m φ I fs) {v : Nat} (h0 : 0 < v) (h1 : v < fs.vals.size) : I.V v ≠ 0 := by
  obtain ⟨S, F, hM⟩ := h.mach
  have := hM.st.vf.ids.V_lo v h0 h1
  intro q; rw [q] at this; have e : (0 : W).toNat = 0 := rfl; omega

/-- **The memo**: the own cell of a frame and the table. -/
theorem EvM.memoLook {m : W → W} {φ : HolFfiState σ} (h : EvM L cells nn ty b m φ I fs) {f n : Nat} (hf : f < fs.frames.size) (hn : n < nn) :
    ∃ g mn me, Memo C AreaM m g ∧ ld32 C m (I.F f <<< (3 : Nat) + 24) = some mn ∧ ld32 C m (I.F f <<< (3 : Nat) + 28) = some me ∧
      (mn = I.N n → me = optW I.V (NM.assoc (f, n) fs.c.ev)) ∧ (mn = 0 → optW I.V (NM.assoc (f, n) fs.c.ev) = 0) ∧
      (mn ≠ I.N n → mn ≠ 0 → g 8 (pair (I.F f) (I.N n)) = optW I.V (NM.assoc (f, n) fs.c.ev)) := by
  obtain ⟨S, F, hM⟩ := h.mach
  obtain ⟨g, g1, -, g3⟩ := hM.memo
  obtain ⟨mn, me, mt, hc⟩ := g3 f hf
  have hl : (if mn = pair (I.F f) (I.N n) &&& 4294967295 then me else if mn = 0 then 0 else g 8 (pair (I.F f) (I.N n))) =
      optW I.V (NM.assoc (f, n) fs.c.ev) := hc.hev n hn
  have hlo : pair (I.F f) (I.N n) &&& 4294967295 = I.N n := pair_lo (hM.idr.F_lt f hf) (hM.idr.N_lt n hn)
  rw [hlo] at hl
  refine ⟨g, mn, me, g1, hc.r1, hc.r2, fun q => ?_, fun q => ?_, fun q1 q2 => ?_⟩
  · rw [ite_eq_left q] at hl; exact hl
  · rw [ite_eq_right (fun q2 => hM.n0 n hn (q2.symm.trans q)), ite_eq_left q] at hl; exact hl.symm
  · rw [ite_eq_right q1, ite_eq_right q2] at hl; exact hl

/-- What a word of the memo says. -/
theorem Pre.memoVal {s : St σ} (h : Pre L cells nn ty b s I fs) {f n : Nat} {w : W} (hw : w = optW I.V (NM.assoc (f, n) fs.c.ev)) :
    (w = 0 → NM.assoc (f, n) fs.c.ev = none) ∧ (w ≠ 0 → ∃ v, NM.assoc (f, n) fs.c.ev = some v ∧ w = I.V v) := by
  cases ha : NM.assoc (f, n) fs.c.ev with
  | none => rw [ha] at hw; exact ⟨fun _ => rfl, fun q => absurd hw q⟩
  | some v =>
    rw [ha] at hw
    obtain ⟨-, -, ⟨v1, v2⟩, -⟩ := h.cok.ev _ (NM.assoc_mem ha)
    exact ⟨fun q => absurd (hw.symm.trans q) (h.evm.V_ne v1 v2), fun _ => ⟨v, rfl, hw⟩⟩

/-- A hit is a strict application. -/
theorem Pre.hit {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {f n v : Nat} (hv : NM.assoc (f, n) fs.c.ev = some v) :
    App2 ops wr n f fs v (orgW wr f n v fs) := by
  obtain ⟨e', a', x', hd', q1, q2, q3⟩ := h.cok.evS _ (NM.assoc_mem hv)
  exact ⟨e', a', x', hd', q1, q2, .inl ⟨q3, .inl ⟨hv, rfl⟩⟩⟩

/-- Nothing changed. -/
theorem EvM.done {s : St σ} (h : EvM L cells nn ty b s.mem s.ffi I fs) {P : Nat → NM.L2.State → IdMap → Prop} {v : Nat} (hP : P v fs I) :
    Res L cells nn ty b s.mem s.ffi I fs P s :=
  ⟨SameF.refl _, v, fs, I, hP, IdExt.refl _ _, rfl, Grow.refl _, h, EvO.refl _ _ _ _⟩

/-- A hit of the copy that notes no origin. -/
theorem Pre.done0 {s : St σ} (h : Pre L cells nn ty b s I fs) {f n v : Nat} (hv : NM.assoc (f, n) fs.c.ev = some v) {x : W} (hx : x = I.V v) :
    Res L cells nn ty b s.mem s.ffi I fs (fun v fs' I' => App2 ops false n f fs v fs' ∧ x = I'.V v) s :=
  h.evm.done ⟨by have := h.hit (wr := false) hv; rwa [orgW_false] at this, hx⟩

/-- A hit of the copy that notes origins. -/
theorem Pre.done1 {s : St σ} (h : Pre L cells nn ty b s I fs) {f n v : Nat} (hf : f < fs.frames.size) (hn : n < nn)
    (hv : NM.assoc (f, n) fs.c.ev = some v) {x : W} (hx : x = I.V v) {l : List W} {g : List W → List W} {Q : SR → St σ → Prop}
    (hl : l.getD 0 0 = x)
    (hQ : ∀ s', Res L cells nn ty b s.mem s.ffi I fs (fun v fs' I' => App2 ops true n f fs v fs' ∧ x = I'.V v) s' → Q (.retv x) s') :
    wp (PM.ev (fun s => ld8 C s.mem (x <<< (5 : Nat) + 20)) fun t =>
      PM.popS g ((if t = 11 then
          PM.ev (fun s => ld64 C s.mem (x <<< (4 : Nat))) fun y =>
            if y = 0 then PM.upd (fun m => st64 C m (x <<< (4 : Nat)) (I.F f <<< (32 : Nat) ||| I.N n)) (PM.pure (SR.norm l))
            else PM.pure (SR.norm l)
        else PM.pure (SR.norm l)).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) Q X s := by
  obtain ⟨-, -, ⟨v1, v2⟩, -⟩ := h.cok.ev _ (NM.assoc_mem hv)
  subst hx
  refine wp_org h.evm h.top v1 v2 hf hn fun m' q1 q2 => wp_pure ?_
  obtain ⟨p1, p2, p3, p4, p5⟩ := orgW_proj true f n v fs
  show Q (.retv (l.getD 0 0)) _
  rw [hl]
  exact hQ _ ⟨SameF.refl _, v, _, I, ⟨h.hit hv, rfl⟩, IdExt.refl _ _, p3, Grow.of_eq p1 p2, q1, q2⟩

/-- **The new entry of the memo**: in the frame's own cell if it is free or the node's, else in the table. -/
theorem wp_ins {s : St σ} (h : EvM L cells nn ty b s.mem s.ffi I fs) (hC : EvC L I nn) {f n v : Nat} (hf : f < fs.frames.size) (hn : n < nn)
    (h0 : 0 < v) (hv : v < fs.vals.size) {K : PM σ SR} {Q : SR → St σ → Prop}
    (hQ : ∀ s5 : St σ, SameF s.ffi s5.ffi → (∃ S F, Mach C s5.mem I S F cells nn (evPut f n v fs) ty) → (∀ a, ¬ AreaS a → s5.mem a = s.mem a) →
      Q (.retv (I.V v)) s5)
    (hK : wp ((Nm.l_memo_put C (I.F f <<< (32 : Nat) ||| I.N n) 8 (I.V v)).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s → wp K Q X s) :
    wp (PM.ev (fun x => ld32 C x.mem (I.F f <<< (3 : Nat) + 24)) fun w =>
      if w = 0 then
        PM.upd (fun m => st32 C m (I.F f <<< (3 : Nat) + 24) (I.N n))
          (PM.upd (fun m => st32 C m (I.F f <<< (3 : Nat) + 28) (I.V v)) (PM.pure (SR.retv (I.V v))))
      else if w = I.N n then PM.upd (fun m => st32 C m (I.F f <<< (3 : Nat) + 28) (I.V v)) (PM.pure (SR.retv (I.V v)))
      else K) Q X s := by
  obtain ⟨S, F, hM⟩ := h.mach
  obtain ⟨-, mn', -, -, k1, -⟩ := h.memoLook hf hn
  refine wp_ev (a := mn') (by exact k1) ?_
  refine wp_ite (fun q => ?_) fun q0 => wp_ite (fun q => ?_) fun q1 => hK ?_
  · obtain ⟨m5, m6, d1, d2, d3, d4⟩ := own_mach hM hf hn h0 hv k1 (.inl q)
    exact wp_upd (m := m5) (by exact d1) (wp_upd (m := m6) (by exact d2) (wp_pure (hQ ⟨m6, s.clock, s.ffi⟩ (SameF.refl _) ⟨S, F, d3⟩ d4)))
  · subst q
    obtain ⟨m6, d2, d3, d4⟩ := same_mach hM hf hn h0 hv k1
    exact wp_upd (m := m6) (by exact d2) (wp_pure (hQ ⟨m6, s.clock, s.ffi⟩ (SameF.refl _) ⟨S, F, d3⟩ d4))
  · refine wp_call ((memo_put_mach (s := s.dec) (fun s => hC.hX 11 s) hM h.hint.hint hf hn h0 hv k1 q0 q1).imp ?_ fun _ _ _ x => wp_throw x)
    rintro r s5 ⟨rfl, d1, d3, d4⟩
    exact wp_pure (hQ s5 d1 ⟨S, F, d3⟩ d4)

/-- The outcome of a strict application that was not in the memo. -/
theorem app2_fin {wr : Bool} {m0 : W → W} {φ0 : HolFfiState σ} {n f a x hd v : Nat} {e : NEnt} {fs3 : NM.L2.State} {I3 : IdMap} {s4 s5 : St σ}
    (hb : TopOK b) (hn : fs.nodes[n]? = some e) (hr : e.row = .app a x hd) (hs : strictHead2 fs hd f = true)
    (hnone : NM.assoc (f, n) fs.c.ev = none) (a2 : Forces ops wr n f fs v fs3) (a1 : SameF φ0 s4.ffi) (b4 : IdExt I I3 fs)
    (b5 : fs3.nodes = fs.nodes) (b6 : Grow fs fs3) (b7 : EvM L cells nn ty b s4.mem s4.ffi I3 (orgW wr f n v fs3)) (b8 : EvO C L.A b m0 s4.mem)
    (c1 : SameF s4.ffi s5.ffi) (c2 : ∃ S F, Mach C s5.mem I3 S F cells nn (evPut f n v (orgW wr f n v fs3)) ty)
    (c3 : ∀ a, ¬ AreaS a → s5.mem a = s4.mem a) :
    Res L cells nn ty b m0 φ0 I fs (fun u fs' I' => App2 ops wr n f fs u fs' ∧ I3.V v = I'.V u) s5 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := orgW_proj wr f n v fs3
  have hg : Grow (orgW wr f n v fs3) (evPut f n v (orgW wr f n v fs3)) := Grow.of_eq rfl rfl
  obtain ⟨q1, q2⟩ := b7.step hb c2 (IdExt.refl _ _) hg rfl rfl rfl rfl (b7.frc.frame (IdExt.refl _ _) hg fun a ha => c3 a fun q => by
    have := q.cases; unfold AreaC at ha; omega) c1 fun a ha _ => c3 a ha
  exact ⟨a1.trans c1, v, _, I3, ⟨⟨e, a, x, hd, hn, hr, .inl ⟨hs, .inr ⟨hnone, fs3, a2, (orgW_evPut wr f n v f n v fs3).symm⟩⟩⟩, rfl⟩, b4,
    p3.trans b5, (b6.trans (Grow.of_eq p1 p2)).trans hg, q1, b8.trans q2⟩

/-- The strictness test. -/
theorem wp_strict {s : St σ} (h : Pre L cells nn ty b s I fs) {f hd : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (hh : hd < nn)
    {x : List W} (hx : x.getD 3 0 = I.F f) {t : W} (ht : ld8 C s.mem (I.N hd <<< (4 : Nat) + 12) = some t) {Q : SR → St σ → Prop}
    (hQ : ∀ s' : St σ, s'.clock ≤ s.clock → s'.mem = s.mem → s'.ffi = s.ffi →
      Q (.norm ((if strictHead2 fs hd f then 1 else 0) :: t :: I.N hd <<< (4 : Nat) :: x)) s') :
    wp (if t = 3 then PM.pure (SR.norm (1 :: t :: I.N hd <<< (4 : Nat) :: x))
        else
          if t = 12 then PM.pure (SR.norm (1 :: t :: I.N hd <<< (4 : Nat) :: x))
          else
            if t = 1 then
              PM.ev (fun s => ld32 C s.mem (I.N hd <<< (4 : Nat))) fun y_1 =>
                (Nm.l_fr_lookup C (x.getD 3 0) y_1).call
                  (fun w =>
                    if w = 0 then PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x))
                    else
                      PM.ev (fun x => ld8 C x.mem (w <<< (5 : Nat) + 20)) fun v_1 =>
                        if v_1 ≠ 8 then
                          if v_1 ≠ 13 then PM.pure (SR.norm (1 :: t :: I.N hd <<< (4 : Nat) :: x))
                          else PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x))
                        else PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x)))
                  PM.throw
            else PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x))) Q X s := by
  have hsz := h.evm.nod.sz
  obtain ⟨eh, heh⟩ := NM.L2.get_of_lt (hsz ▸ hh)
  have hrow := (h.evm.nod.row hd eh heh).row
  have key : ∀ (T : W) (c : Bool), T = t → strictHead2 fs hd f = c → (T = 3 ∨ T = 12 → c = true) → (T ≠ 3 → T ≠ 12 → T ≠ 1 → c = false) → T ≠ 1 →
      wp (if t = 3 then PM.pure (SR.norm (1 :: t :: I.N hd <<< (4 : Nat) :: x)) else if t = 12 then PM.pure (SR.norm (1 :: t :: I.N hd <<< (4 : Nat) :: x))
          else if t = 1 then
              PM.ev (fun s => ld32 C s.mem (I.N hd <<< (4 : Nat))) fun y_1 =>
                (Nm.l_fr_lookup C (x.getD 3 0) y_1).call
                  (fun w =>
                    if w = 0 then PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x))
                    else
                      PM.ev (fun x => ld8 C x.mem (w <<< (5 : Nat) + 20)) fun v_1 =>
                        if v_1 ≠ 8 then
                          if v_1 ≠ 13 then PM.pure (SR.norm (1 :: t :: I.N hd <<< (4 : Nat) :: x))
                          else PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x))
                        else PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x)))
                  PM.throw
            else PM.pure (SR.norm (0 :: t :: I.N hd <<< (4 : Nat) :: x))) Q X s := by
    rintro T c rfl hc h1 h2 h3
    have := hQ s (Nat.le_refl _) rfl rfl
    rw [hc] at this
    refine wp_ite (fun q => wp_pure ?_) fun q3 => wp_ite (fun q => wp_pure ?_) fun q12 => wp_ite (fun q => absurd q h3) fun _ => wp_pure ?_
    · rw [h1 (.inl q)] at this; exact this
    · rw [h1 (.inr q)] at this; exact this
    · rw [h2 q3 q12 h3] at this; exact this
  cases hr : eh.row with
  | bvar i =>
    rw [hr] at hrow
    obtain ⟨t1, t2, t3⟩ := hrow
    obtain rfl : (1 : W) = t := Option.some.inj (t1.symm.trans ht)
    refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ =>
      wp_ite (fun _ => ?_) fun q => (q rfl).elim
    refine wp_ev (a := nw i) (by exact t2) ?_
    obtain ⟨S, F, hM⟩ := h.evm.mach
    rw [hx]
    refine wp_callC (N := s.clock) (Nat.le_refl _) (fun _ => fr_lookup_wp (s := s.dec) hM h.evm.far hf (nw i)) ?_
    rintro w s' hc' ⟨e1, e2, rfl⟩
    have e1 : s'.mem = s.mem := e1
    have e2 : s'.ffi = s.ffi := e2
    rw [nw_toNat t3]
    have hq := hQ s' hc' e1 e2
    have hlt := NM.L2.frLookup_lt h.wf hf i
    have hsh : strictHead2 fs hd f = if frLookup fs f i = 0 then false else
        match fs.vals[frLookup fs f i]? with | some r => !r.isLamOrThunk | none => false := by
      unfold strictHead2; simp only [heh, hr]; rfl
    generalize frLookup fs f i = v at hlt hsh ⊢
    by_cases hv : v = 0
    · subst hv
      rw [hsh] at hq
      exact wp_ite (fun _ => wp_pure hq) fun q => absurd hM.v0 q
    · have hv0 := Nat.pos_of_ne_zero hv
      obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hlt
      obtain ⟨tv, w1, w2⟩ := hM.vtag hv0 hrv
      rw [hsh, ite_eq_right hv, hrv] at hq
      refine wp_ite (fun q => absurd q (h.evm.V_ne hv0 hlt)) fun _ => wp_ev (a := tv) (by rw [e1]; exact w1) ?_
      cases hl : rv.isLamOrThunk with
      | true =>
        simp only [hl] at hq
        exact wp_ite (fun q8 => wp_ite (fun q13 => absurd (w2.mpr hl) fun q => q.elim q8 q13) fun _ => wp_pure hq) fun _ => wp_pure hq
      | false =>
        simp only [hl] at hq
        have hn8 : ¬ (tv = 8 ∨ tv = 13) := fun q => by have := w2.mp q; rw [hl] at this; exact nomatch this
        exact wp_ite (fun _ => wp_ite (fun _ => wp_pure hq) fun q => absurd (.inr (Decidable.not_not.mp q)) hn8)
          fun q => absurd (.inl (Decidable.not_not.mp q)) hn8
  | const c ls => rw [hr] at hrow; exact key 3 true (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (fun _ => rfl) (fun q => absurd rfl q) (by decide)
  | proj a c d => rw [hr] at hrow; exact key 12 true (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (fun _ => rfl) (fun _ q => absurd rfl q) (by decide)
  | sort l => rw [hr] at hrow; exact key 2 false (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (by decide) (fun _ _ _ => rfl) (by decide)
  | app a c d => rw [hr] at hrow; exact key 4 false (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (by decide) (fun _ _ _ => rfl) (by decide)
  | lam a c => rw [hr] at hrow; exact key 5 false (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (by decide) (fun _ _ _ => rfl) (by decide)
  | pi a c => rw [hr] at hrow; exact key 6 false (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (by decide) (fun _ _ _ => rfl) (by decide)
  | letE a c d => rw [hr] at hrow; exact key 7 false (Option.some.inj (hrow.1.symm.trans ht)) (by simp [strictHead2, heh, hr]) (by decide) (fun _ _ _ => rfl) (by decide)
  | lit k y =>
    rw [hr] at hrow
    obtain ⟨t1, k1, k2, -⟩ := hrow
    have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    refine key (nw (k + 6)) false (Option.some.inj (t1.symm.trans ht)) (by simp [strictHead2, heh, hr]) ?_ (fun _ _ _ => rfl) ?_ <;>
      rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem NodeRep.tag {m : W → W} (h : NodeRep C m I nn fs.nodes) {n : Nat} (hn : n < nn) :
    ∃ t, ld8 C m (I.N n <<< (4 : Nat) + 12) = some t := by
  obtain ⟨e, he⟩ := NM.L2.get_of_lt (h.sz ▸ hn : n < fs.nodes.size)
  have hr := (h.row n e he).row
  cases hr' : e.row <;> rw [hr'] at hr <;> exact ⟨_, hr.1⟩

theorem Fd_force_appw {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [102, 111, 114, 99, 101, 95, 97, 112, 112, 119]) [a0, a1] = Nm.l_force_appw C a0 a1 := by
  unfold Fd; rw [Nm.F_force_appw h]; rfl
theorem Fd_evalw_app2 {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 119, 95, 97, 112, 112, 50]) [a0, a1] = Nm.l_evalw_app2 C a0 a1 := by
  unfold Fd; rw [Nm.F_evalw_app2 h]; rfl
theorem Fd_evalw_app1 {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 119, 95, 97, 112, 112, 49]) [a0, a1] = Nm.l_evalw_app1 C a0 a1 := by
  unfold Fd; rw [Nm.F_evalw_app1 h]; rfl

noncomputable def lApp2 (C : Ctx) (wr : Bool) (a b : W) : PM σ W := match wr with | false => Nm.l_eval_app2 C a b | true => Nm.l_evalw_app2 C a b
noncomputable def lApp1 (C : Ctx) (wr : Bool) (a b : W) : PM σ W := match wr with | false => Nm.l_eval_app1 C a b | true => Nm.l_evalw_app1 C a b

/-- **`eval_app2`** and `evalw_app2`. -/
theorem eval_app2_wp {wr : Bool} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {N : Nat} (hE : EvalAt L cells nn ty wr N (lEval C wr))
    {s : St σ} (h : Pre L cells nn ty b s I fs) (hN : s.clock ≤ N) {n f a x hd : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[f]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .app a x hd) :
    wp (lApp2 C wr (I.N n) (I.F f)) (fun y s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => App2 ops wr n f fs v fs' ∧ y = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨-, -, -, t3, -, -, hh⟩ := hrow
  have hl : n < nn := h.evm.nod.sz ▸ lt_of_get? hn
  obtain ⟨t, ht⟩ := h.evm.nod.tag hh
  obtain ⟨g, mn, me, g0, g1, g2, g3, g4, g5⟩ := h.evm.memoLook (lt_of_get? hf) hl
  cases wr
  all_goals
    dsimp only [lApp2, Nm.l_eval_app2, Nm.l_evalw_app2, Nm.s_eval_app2, Nm.s_evalw_app2]
    refine wp_ev (a := mn) (by exact g1) (wp_retS ?_)
    refine wp_seqI (fun vs s' => s'.clock ≤ s.clock ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      vs = [mn, I.F f <<< (3 : Nat), I.N n, I.F f] ∧ NM.assoc (f, n) fs.c.ev = none) ?_ ?_
    · refine wp_ite (fun q => ?_) fun q => wp_ite (fun q0 => wp_pure ?_) fun q0 => ?_
      · obtain ⟨m1, m2⟩ := h.memoVal (g3 q)
        refine wp_ev (a := me) (by exact g2) (wp_ite (fun q1 => wp_pure ⟨Nat.le_refl _, rfl, rfl, rfl, m1 q1⟩) fun q1 => ?_)
        obtain ⟨v, v1, v2⟩ := m2 q1
        first
          | exact wp_pure (h.done0 v1 v2)
          | exact h.done1 (lt_of_get? hf) hl v1 v2 rfl fun _ q => q
      · exact ⟨Nat.le_refl _, rfl, rfl, rfl, (h.memoVal (w := 0) (g4 q0).symm).1 rfl⟩
      · obtain ⟨m1, m2⟩ := h.memoVal (g5 q q0)
        refine wp_callC (N := s.clock) (Nat.le_refl _) (fun _ => (show wp (Memo.l_memo_row C _) _ _ _ from
          (memo_row_val (s := s.dec) g0 (pair (I.F f) (I.N n))).imp (fun _ _ x => x) fun _ _ _ x => x.elim)) ?_
        rintro w ⟨m', c', f'⟩ hc' ⟨e1, e2, hw⟩
        obtain rfl : m' = s.mem := e1
        obtain rfl : f' = s.ffi := e2
        rcases hw with ⟨rfl, hw⟩ | ⟨hw0, hw⟩
        · exact wp_ite (fun _ => wp_pure ⟨hc', rfl, rfl, rfl, m1 (hw 8)⟩) fun q => absurd rfl q
        · refine wp_ite (fun q => absurd q hw0) fun _ => wp_ev (a := g 8 (pair (I.F f) (I.N n))) (by exact hw 8 (.inl rfl)) ?_
          refine wp_ite (fun q1 => wp_pure ⟨hc', rfl, rfl, rfl, m1 q1⟩) fun q1 => ?_
          obtain ⟨v, v1, v2⟩ := m2 q1
          have h' : Pre L cells nn ty b ⟨s.mem, c', s.ffi⟩ I fs := ⟨h.evm, h.evc, h.top, h.wf, h.cok⟩
          first
          | exact wp_pure (h'.done0 v1 v2)
          | exact h'.done1 (lt_of_get? hf) hl v1 v2 rfl fun _ q => q
    rintro vs ⟨m1, c1, f1⟩ ⟨hc1, rfl, rfl, rfl, hnone⟩
    refine wp_ev (a := I.N hd) (by exact t3) (wp_ev (a := t) (by exact ht) (wp_popS (wp_seqS ?_)))
    refine wp_strict (s := ⟨s.mem, c1, s.ffi⟩) ⟨h.evm, h.evc, h.top, h.wf, h.cok⟩ hf hh rfl ht ?_
    rintro ⟨m2, c2, f2⟩ hc2 rfl rfl
    show wp _ _ _ _
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    obtain ⟨eh, heh⟩ := NM.L2.get_of_lt (h.evm.nod.sz ▸ hh : hd < fs.nodes.size)
    rcases hs : strictHead2 fs hd f with _ | _
    · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      obtain ⟨vd, hvd⟩ := (h.evm.inst hf).2.2
      refine wp_call ((h.evm.intern (s := ⟨s.mem, c2 - 1, s.ffi⟩) h.evc h.top (r := .thunk n f) (tag := 13) (a := I.N n) (c := I.F f) (k := 0) (vd := vd)
        ⟨hl, lt_of_get? hf⟩ rfl ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => hvd, fun _ q => absurd (by decide) q⟩).imp
        (fun y s' hy => wp_pure (hy.imp ?_)) fun _ _ _ x => wp_throw x)
      rintro v fs' I' ⟨q1, q2, -⟩
      exact ⟨⟨e, a, x, hd, hn, hr, .inr ⟨hs, q1⟩⟩, q2⟩
    · refine wp_ite (fun q => absurd q (by decide)) fun _ => ?_
      have hst : NM.strictHead (absN fs.atoms fs.nodes n).getAppFn (absF fs f) = true := by
        rw [NM.L2.strictHead2_eq h.wf heh hf, (h.wf.nodes.head n e a x hd hn hr).2] at hs
        rw [NM.L2.absN_eq (h.wf.nodes.kids n e hn) hn, hr]; exact hs
      first | rw [Fd_force_app hctx] | rw [Fd_force_appw hctx]
      refine wp_callC (N := N) (show c2 ≤ N from Nat.le_trans hc2 (Nat.le_trans hc1 hN)) (fun _ => force_app_wp (s := ⟨s.mem, c2 - 1, s.ffi⟩) hctx hops hE
        ⟨h.evm, h.evc, h.top, h.wf, h.cok⟩ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hc2 (Nat.le_trans hc1 hN))) hf hn hr hst) ?_
      rintro w s4 - ⟨a1, v, fs3, I3, ⟨⟨a2, a3, a4⟩, rfl⟩, b4, b5, b6, b7, b8⟩
      have hf3 : f < fs3.frames.size := lt_of_get? (b6.frames f fr hf)
      have eF : I.F f = I3.F f := (b4.F f (lt_of_get? hf)).symm
      have eN : I.N n = I3.N n := by rw [b4.N]
      rw [eF, eN]
      have hC3 := h.evc.ext b4
      first
      | refine wp_ins (fs := fs3) b7 hC3 hf3 hl a3 a4 (fun s5 c1 c2 c3 => ?_) fun q => wp_popS q
        exact app2_fin (wr := false) (s4 := s4) h.top hn hr hs hnone a2 a1 b4 b5 b6 (by rw [orgW_false]; exact b7) b8 c1 (by rw [orgW_false]; exact c2) c3
      | refine wp_org b7 h.top a3 a4 hf3 hl fun m' z1 z2 => ?_
        obtain ⟨p1, p2, -⟩ := orgW_proj true f n v fs3
        refine wp_ins (s := ⟨m', s4.clock, s4.ffi⟩) z1 hC3 (by rw [p2]; exact hf3) hl a3 (by rw [p1]; exact a4) (fun s5 c1 c2 c3 => ?_) fun q => q
        exact app2_fin (wr := true) (s4 := ⟨m', s4.clock, s4.ffi⟩) h.top hn hr hs hnone a2 a1 b4 b5 b6 z1 (b8.trans z2) c1 c2 c3

/-- **`eval_app1`.** -/
theorem eval_app1_wp {wr : Bool} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {N : Nat} (hE : EvalAt L cells nn ty wr N (lEval C wr))
    {s : St σ} (h : Pre L cells nn ty b s I fs) (hN : s.clock ≤ N) {n env a x hd : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .app a x hd) :
    wp (lApp1 C wr (I.N n) (I.F env)) (fun y s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ y = I'.V v) s') X s := by
  cases wr
  all_goals
    dsimp only [lApp1, Nm.l_eval_app1, Nm.l_evalw_app1, Nm.s_eval_app1, Nm.s_evalw_app1]
    refine wp_retS (wp_callC hN (fun _ => h.evm.frFor (s := s.dec) h.evc h.top hf hn) ?_)
    rintro w s1 hc1 ⟨b1, f, fs1, I1, ⟨b2, rfl, b3⟩, b4, b5, b6, b7, b8⟩
    obtain ⟨c1, c2, ⟨fr1, c3⟩, -⟩ := NM.L2.frFor_spec h.wf hn hf b2
    have c4 := h.cok.mono h.wf c1 (NM.L2.frFor_c b2)
    rw [show I.N n = I1.N n by rw [b4.N]]
    first | rw [Fd_eval_app2 hctx] | rw [Fd_evalw_app2 hctx]
    refine wp_popS (wp_callC hc1 (fun _ => eval_app2_wp (s := s1.dec) hctx hops hE ⟨b7, h.evc.ext b4, h.top, c2, c4⟩
      (Nat.le_trans (Nat.sub_le _ _) hc1) c3 (by rw [b5]; exact hn) hr) ?_)
    rintro y s2 - hy
    refine wp_pure (Res.after (s1 := s1.dec) b1 b4 b5 b6 b8 (hy.imp ?_))
    rintro v fs' I' ⟨q1, q2⟩
    exact ⟨q1.evals b2 b5, q2⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.App2.evals
#print axioms ConPanqueque.Lift.Stores.eval_app1_wp
