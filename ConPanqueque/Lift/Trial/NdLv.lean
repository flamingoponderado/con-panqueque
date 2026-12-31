import ConPanqueque.Lift.Trial.NdPun

/-!
# Trial: the parameter set of a level and of a list of levels

`fe_lv_pset`, `fe_ll_pset`: the set has every parameter that occurs.  Both keep a column of answers.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

def LVM (l : Nat) : W := 124554051584 + nw l <<< (2 : Nat)
def LSM (l : Nat) : W := 125627793408 + nw l <<< (2 : Nat)

theorem LVM_nat {l : Nat} (h : l < 2 ^ 28) : (LVM l).toNat = 124554051584 + 4 * l := by
  unfold LVM; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (124554051584 : W).toNat = 124554051584 from rfl]; omega
theorem LSM_nat {l : Nat} (h : l < 2 ^ 26) : (LSM l).toNat = 125627793408 + 4 * l := by
  unfold LSM; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (125627793408 : W).toNat = 125627793408 from rfl]; omega

/-- The parameters of the level are in the set. -/
def LvIn (A : Atoms) (L : List W) (l : Level) : Prop := l.allParamsDefined (nms A L) = true

theorem LvIn.mono {A : Atoms} {L M : List W} {l : Level} (h : LvIn A L l) (s : SubL L M) : LvIn A M l :=
  lvl_mono (fun x hx => by
    unfold nms at hx ⊢
    obtain ⟨w, h1, h2⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨w, s w h1, h2⟩) l h

/-- **The state of the sets and the two columns.**  `m0`: the memory whose level store is meant. -/
structure PvSt (C : Ctx) (m0 : W → W) (A : Atoms) (m : W → W) (ps : Nat → List W) (n P : Nat) : Prop where
  sets : PsC C m ps n P
  pun : PunC m ps n
  lv : ∀ l, l < 2 ^ 28 → ∀ v, ld32 C m (LVM l) = some v → v = 0 ∨ ∃ i, i < n ∧ l < A.nl ∧ v = nw (i + 1) ∧ LvIn A (ps i) (A.lvl l)
  ls : ∀ j, j < 2 ^ 26 → ∀ v, ld32 C m (LSM j) = some v → v = 0 ∨ ∃ i, i < n ∧ j < A.nls ∧ v = nw (i + 1) ∧ ∀ l ∈ A.lvls j, LvIn A (ps i) l
  same : ∀ q : W, 86973087744 ≤ q.toNat → q.toNat < 94489280512 → m q = m0 q

/-- The words that may change. -/
def PvOwn (q : W) : Prop := PuOwn q ∨ (124554051584 ≤ q.toNat ∧ q.toNat < 125896228864)

/-- **What a call does.** -/
structure PvRes (C : Ctx) (m0 : W → W) (A : Atoms) (ps : Nat → List W) (n P : Nat) (s s' : St σ) (ps' : Nat → List W) (n' P' : Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  fr : ∀ q, ¬ PvOwn q → s'.mem q = s.mem q
  nn : n ≤ n'
  pp : P ≤ P'
  ext : ∀ j, j < n → ps' j = ps j
  st : PvSt C m0 A s'.mem ps' n' P'

theorem PvRes.refl {C : Ctx} {m0 : W → W} {A : Atoms} {ps : Nat → List W} {n P : Nat} {s : St σ} (h : PvSt C m0 A s.mem ps n P) : PvRes C m0 A ps n P s s ps n P :=
  ⟨.refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, h⟩

theorem PvRes.trans {C : Ctx} {m0 : W → W} {A : Atoms} {ps ps' ps'' : Nat → List W} {n n' n'' P P' P'' : Nat} {s s' s'' : St σ} (h : PvRes C m0 A ps n P s s' ps' n' P') (h' : PvRes C m0 A ps' n' P' s' s'' ps'' n'' P'') :
    PvRes C m0 A ps n P s s'' ps'' n'' P'' :=
  ⟨h.ffi.trans h'.ffi, fun q hq => (h'.fr q hq).trans (h.fr q hq), Nat.le_trans h.nn h'.nn, Nat.le_trans h.pp h'.pp,
    fun j hj => (h'.ext j (Nat.lt_of_lt_of_le hj h.nn)).trans (h.ext j hj), h'.st⟩

/-- The sets' words are not the columns' and not the levels'. -/
theorem puown_apart {q : W} (h : PuOwn q) : ¬ (124554051584 ≤ q.toNat ∧ q.toNat < 125896228864) ∧ ¬ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) := by
  rcases h with h | h | h | rfl
  · rcases h with rfl | rfl | h | h
    · decide
    · decide
    · omega
    · have := ownPS h; omega
  · unfold InArg at h; omega
  · omega
  · decide

/-- A step of the sets alone. -/
theorem PuRes.pv {C : Ctx} {m0 : W → W} {A : Atoms} {ps ps' : Nat → List W} {n n' P P' : Nat} {s s' : St σ} (h : PuRes C ps n P s s' ps' n' P') (h0 : PvSt C m0 A s.mem ps n P) : PvRes C m0 A ps n P s s' ps' n' P' := by
  have hn := h.nn
  refine ⟨h.ffi, fun q hq => h.fr q fun c => hq (.inl c), h.nn, h.pp, h.ext, h.sets, h.pun, fun l hl v hv => ?_, fun j hj v hv => ?_, fun q a b => ?_⟩
  · have a := LVM_nat hl; have b := align8_toNat (LVM l)
    rw [ld32_congr (by omega) (h.fr _ fun c => (puown_apart c).1 (by omega))] at hv
    refine (h0.lv l hl v hv).imp id fun ⟨i, i1, i2, i3, i4⟩ => ⟨i, by omega, i2, i3, by rw [h.ext i i1]; exact i4⟩
  · have a := LSM_nat hj; have b := align8_toNat (LSM j)
    rw [ld32_congr (by omega) (h.fr _ fun c => (puown_apart c).1 (by omega))] at hv
    refine (h0.ls j hj v hv).imp id fun ⟨i, i1, i2, i3, i4⟩ => ⟨i, by omega, i2, i3, by rw [h.ext i i1]; exact i4⟩
  · rw [h.fr q fun c => (puown_apart c).2 ⟨a, b⟩]; exact h0.same q a b

theorem pvcol_not {q : W} (h : 124554051584 ≤ q.toNat ∧ q.toNat < 125896228864) : ¬ PuOwn q := fun c => (puown_apart c).1 h

/-- A column entry is written. -/
theorem PvSt.col {C : Ctx} (hA : DomAll C) {m0 : W → W} {A : Atoms} {m m' : W → W} {ps : Nat → List W} {n P : Nat} (h : PvSt C m0 A m ps n P) {q : W} (hq : 124554051584 ≤ q.toNat ∧ q.toNat < 125896228864) (q4 : q.toNat % 4 = 0)
    {r : Nat} (e1 : ld32 C m' q = some (nw (r + 1))) (e2 : ∀ b, b.toNat % 4 = 0 → b ≠ q → ld32 C m' b = ld32 C m b) (e3 : ∀ b, b ≠ align8 q → m' b = m b)
    (h1 : ∀ l, l < 2 ^ 28 → q = LVM l → r < n ∧ l < A.nl ∧ LvIn A (ps r) (A.lvl l)) (h2 : ∀ j, j < 2 ^ 26 → q = LSM j → r < n ∧ j < A.nls ∧ ∀ l ∈ A.lvls j, LvIn A (ps r) l) : PvSt C m0 A m' ps n P := by
  have q8 := align8_toNat q
  have hne : ∀ b, PuOwn b → b ≠ align8 q := fun b hb e => (puown_apart hb).1 (by rw [e]; omega)
  refine ⟨h.sets.keep hA fun b hb => e3 b (hne b (.inl hb)), h.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => e3 _ (hne _ (ceA_puown hk).1), fun l hl v hv => ?_, fun j hj v hv => ?_, fun b b1 b2 => ?_⟩
  · have a := LVM_nat hl
    by_cases c : LVM l = q
    · obtain ⟨i1, i2, i3⟩ := h1 l hl c.symm
      rw [c, e1] at hv
      exact .inr ⟨r, i1, i2, (Option.some.inj hv).symm, i3⟩
    · rw [e2 _ (by omega) c] at hv; exact h.lv l hl v hv
  · have a := LSM_nat hj
    by_cases c : LSM j = q
    · obtain ⟨i1, i2, i3⟩ := h2 j hj c.symm
      rw [c, e1] at hv
      exact .inr ⟨r, i1, i2, (Option.some.inj hv).symm, i3⟩
    · rw [e2 _ (by omega) c] at hv; exact h.ls j hj v hv
  · rw [e3 b (ne_of_toNat (by omega))]; exact h.same b b1 b2

/-- What a call answers for the levels `Ls`. -/
def LvP (C : Ctx) (m0 : W → W) (A : Atoms) (ps : Nat → List W) (n P : Nat) (Ls : List Level) (s : St σ) (w : W) (s' : St σ) : Prop :=
  ∃ r ps' n' P', w = nw r ∧ r < n' ∧ PvRes C m0 A ps n P s s' ps' n' P' ∧ ∀ l ∈ Ls, LvIn A (ps' r) l

/-- A write in the scratch area. -/
theorem arg_step {C : Ctx} (hA : DomAll C) {ps : Nat → List W} {n P : Nat} {s : St σ} {m1 : W → W} {c : Nat} (h : PsC C s.mem ps n P) (hu : PunC s.mem ps n) (o : ∀ q, ¬ InArg q → m1 q = s.mem q) :
    PuRes C ps n P s ⟨m1, c, s.ffi⟩ ps n P :=
  ⟨.refl _, fun q hq => o q fun c => hq (.inr (.inl c)), Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, h.keep hA fun q hq => o q (psown_apart hq).1,
    hu.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => o _ fun c => by have := ceA_nat hk; unfold InArg at c; omega⟩

theorem PsPost.pu {C : Ctx} {ps : Nat → List W} {n P : Nat} {L : List W} {s s' : St σ} {w : W} (h : PsPost C ps n P L s w s') (hu : PunC s.mem ps n) :
    ∃ r ps' n' P', w = nw r ∧ r < n' ∧ PuRes C ps n P s s' ps' n' P' ∧ ps' r = L := by
  obtain ⟨h1, h2, r, ps', n', P', h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨r, ps', n', P', h3, h4, ⟨h1, fun q hq => h2 q fun c => hq (.inl c), h6, h7, h8, h9, hu.mono h6 h8 fun k hk => h2 _ (ceA_puown hk).2⟩, h5⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {m0 : W → W} {A : Atoms}

/-- Reads of the level store. -/
theorem PvSt.lvr {m : W → W} {ps : Nat → List W} {n P : Nat} (h : PvSt C m0 A m ps n P) (hL : LvRep C m0 A) {j : Nat} (hj : j < A.nl) (h0 : A.lvl j ≠ .zero) :
    ∃ t x y, ld8 C m (LVA j + 8) = some (nw t) ∧ ld32 C m (LVA j) = some (nw x) ∧ ld32 C m (LVA j + 4) = some (nw y) ∧ LvDen A j t x y (A.lvl j) := by
  obtain ⟨t, x, y, a1, a2, a3, a4⟩ := hL.row hj h0
  have hc := hL.cap
  have e := LVA_toNat (j := j) (by omega)
  have e4 : (LVA j + 4).toNat = (LVA j).toNat + 4 := addK _ 4 (by omega)
  have e8 : (LVA j + 8).toNat = (LVA j).toNat + 8 := addK _ 8 (by omega)
  have b0 := align8_toNat (LVA j); have b4 := align8_toNat (LVA j + 4); have b8 := align8_toNat (LVA j + 8)
  exact ⟨t, x, y, (ld8_congr (h.same _ (by omega) (by omega))).trans a1, (ld32_congr (by omega) (h.same _ (by omega) (by omega))).trans a2, (ld32_congr (by omega) (h.same _ (by omega) (by omega))).trans a3, a4⟩

theorem param_in (x : Nat) (hx : x < 2 ^ 28) : LvIn A [nw x] (.param (A.name x)) := by
  unfold LvIn nms
  simp only [Level.allParamsDefined, List.map_cons, List.map_nil, nw_toNat (show x < 2 ^ 32 by omega), List.contains_iff_mem, List.mem_singleton]

theorem Fd_lvps {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 108, 118, 95, 112, 115, 101, 116]) [a0] = Nm.l_fe_lv_pset C a0 := by
  unfold Fd; rw [Nm.F_fe_lv_pset h]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **`fe_lv_pset`.** -/
theorem lv_pset_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hL : LvRep C m0 A) : ∀ (j : Nat) (s : St σ) (ps : Nat → List W) (n P : Nat), DropOk s.ffi relName →
    PvSt C m0 A s.mem ps n P → j < A.nl → wp (Nm.l_fe_lv_pset C (nw j)) (LvP C m0 A ps n P [A.lvl j] s) X s := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro s ps n P hf h hj
  have hcL := hL.cap
  have hc := h.sets.cap; have hps := h.sets.pos
  dsimp only [Nm.l_fe_lv_pset, Nm.s_fe_lv_pset]
  refine wp_ite (fun e => wp_pure ?_) fun e => ?_
  · obtain rfl : j = 0 := nw_inj (by omega) (by decide) e
    exact ⟨0, ps, n, P, rfl, hps, .refl h, fun l hl => by rw [List.mem_singleton.1 hl, hL.zero]; rfl⟩
  have j0 : 0 < j := Nat.pos_of_ne_zero fun c => e (by rw [c]; rfl)
  have aM := LVM_nat (l := j) (by omega)
  have q8 := align8_toNat (LVM j)
  have dM : C.dom (align8 (LVM j)) = true := hA _ (by omega) (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, ld32 C s.mem (LVM j) = some v := ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left dM]⟩
  refine wp_ev (a := v) (by exact hv) (wp_ite (fun v0 => ?_) fun v0 => ?_)
  case refine_2 =>
    -- known
    obtain ⟨i, i1, i2, i3, i4⟩ := (h.lv j (by omega) v hv).resolve_left v0
    have : v - 1 = nw i := by
      rw [i3]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
    rw [this]
    exact wp_pure ⟨i, ps, n, P, rfl, i1, .refl h, fun l hl => by rw [List.mem_singleton.1 hl]; exact i4⟩
  have hz : A.lvl j ≠ .zero := fun c => by
    have := hL.ok.inj 0 j (by omega) hj (hL.zero.trans c.symm); omega
  obtain ⟨t, x, y, a1, a2, a3, hd⟩ := h.lvr hL hj hz
  have hbd := hd.bd (by omega)
  refine wp_ev (a := nw t) (by exact a1) (wp_retS (wp_seqI (fun vs s' => ∃ r, vs = [nw r, nw t, v, nw j] ∧ ∃ ps' n' P', r < n' ∧ PvRes C m0 A ps n P s s' ps' n' P' ∧ LvIn A (ps' r) (A.lvl j)) ?_ ?_))
  · refine wp_ite (fun g => ?_) fun g => ?_
    · -- a parameter
      have t4 : t = 4 := nw_inj (by omega) (by decide) g
      have hx : A.lvl j = .param (A.name x) := by
        rcases hd with ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, -, -, d⟩
        · omega
        · omega
        · omega
        · exact d
      refine wp_ev (a := nw x) (by exact a2) ?_
      have hx32 : (nw x).toNat < 2 ^ 32 := by rw [nw_toNat (by omega)]; omega
      obtain ⟨m1, b1, b2, b3⟩ := snoc_st (C := C) (p := 136368357376) (M := []) (v := nw x) hA (m := s.mem) ⟨by decide, by decide, fun j x hx => by cases hx⟩ hx32 (by decide) (by decide)
      rw [List.length_nil, slot4_zero] at b1 b3
      have o1 : ∀ q, ¬ InArg q → m1 q = s.mem q := fun q hq => b3 q fun c => hq (by rw [c]; unfold InArg; decide)
      refine wp_upd (m := m1) (by exact b1) ?_
      have R1 : ∀ c, PuRes C ps n P s ⟨m1, c, s.ffi⟩ ps n P := fun c => arg_step hA h.sets h.pun o1
      refine wp_call ((ps_intern_wp (s := St.dec ⟨m1, _, s.ffi⟩) hA hX hf (R1 0).sets b2 (fun z hz => by rw [List.mem_singleton.1 hz]; exact hx32) ⟨by decide, by show 136368357376 + 4 * 1 ≤ 176898965504; decide⟩ (by show 1 < 2 ^ 32; decide)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 hp
      obtain ⟨r, ps', n', P', rfl, r1, R2, e⟩ := hp.pu (R1 0).pun
      have R := ((R1 0).trans ⟨R2.ffi, R2.fr, R2.nn, R2.pp, R2.ext, R2.sets, R2.pun⟩).pv h
      exact wp_pure ⟨r, rfl, ps', n', P', r1, ⟨R.ffi, R.fr, R.nn, R.pp, R.ext, R.st⟩, by rw [e, hx]; exact param_in x hbd.2.2.1⟩
    · have hx : x < j := by
        rcases hd with ⟨-, -, c, -⟩ | ⟨-, c, -⟩ | ⟨-, c, -⟩ | ⟨c, -⟩
        · exact c
        · exact c
        · exact c
        · exact absurd (by rw [c]; rfl) g
      refine wp_ev (a := nw x) (by exact a2) (wp_seqS ?_)
      rw [Fd_lvps hctx]
      refine wp_call ((ih x hx _ ps n P (by exact hf) (by exact h) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s1 ⟨r1, ps1, n1, P1, rfl, k1, R1, i1⟩
      have i1 := i1 _ (List.mem_singleton_self _)
      have R1 : PvRes C m0 A ps n P s s1 ps1 n1 P1 := ⟨R1.ffi, R1.fr, R1.nn, R1.pp, R1.ext, R1.st⟩
      refine wp_pure ?_
      show wp _ _ _ _
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      refine wp_ite (fun g2 => ?_) fun g2 => wp_pure ?_
      · have hy : y < j ∧ ∀ L, LvIn A L (A.lvl x) → LvIn A L (A.lvl y) → LvIn A L (A.lvl j) := by
          rcases hd with ⟨c, -⟩ | ⟨-, -, c, d⟩ | ⟨-, -, c, d⟩ | ⟨c, -⟩
          · exact absurd (by rw [c]; rfl) g2
          · exact ⟨c, fun L p q => by rw [d]; unfold LvIn at *; simp only [Level.allParamsDefined, p, q, Bool.and_self]⟩
          · exact ⟨c, fun L p q => by rw [d]; unfold LvIn at *; simp only [Level.allParamsDefined, p, q, Bool.and_self]⟩
          · exact absurd (by rw [c]; rfl) g
        obtain ⟨-, -, -, -, -, c3, c4⟩ := h.lvr hL hj hz
        have a3' : ld32 C s1.mem (LVA j + 4) = some (nw y) := by
          have e := LVA_toNat (j := j) (by omega)
          have e4 : (LVA j + 4).toNat = (LVA j).toNat + 4 := addK _ 4 (by omega)
          have b4 := align8_toNat (LVA j + 4)
          rw [← a3]; exact ld32_congr (by omega) ((R1.st.same _ (by omega) (by omega)).trans (h.same _ (by omega) (by omega)).symm)
        refine wp_ev (a := nw y) (by exact a3') ?_
        rw [Fd_lvps hctx]
        refine wp_call ((ih y hy.1 _ ps1 n1 P1 (by exact hf.same R1.ffi) (by exact R1.st) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s2 ⟨r2, ps2, n2, P2, rfl, k2, R2, i2⟩
        have i2 := i2 _ (List.mem_singleton_self _)
        have R2 : PvRes C m0 A ps1 n1 P1 s1 s2 ps2 n2 P2 := ⟨R2.ffi, R2.fr, R2.nn, R2.pp, R2.ext, R2.st⟩
        have R12 := R1.trans R2
        have hn2 := R2.nn
        refine wp_popS (wp_call ((pun_wp (s := s2.dec) hA hX (hf.same R12.ffi) R2.st.sets R2.st.pun (a := r1) (b := r2) (by omega) k2).imp ?_ fun _ _ _ x => wp_throw x))
        rintro w s3 ⟨r3, ps3, n3, P3, rfl, k3, R3, u1, u2⟩
        have R3 : PvRes C m0 A ps2 n2 P2 s2 s3 ps3 n3 P3 := PuRes.pv ⟨R3.ffi, R3.fr, R3.nn, R3.pp, R3.ext, R3.sets, R3.pun⟩ R2.st
        refine wp_pure ⟨r3, rfl, ps3, n3, P3, k3, R12.trans R3, hy.2 _ (i1.mono ?_) (i2.mono u2)⟩
        rw [← R2.ext r1 k1]; exact u1
      · refine ⟨r1, rfl, ps1, n1, P1, k1, R1, ?_⟩
        rcases hd with ⟨c, -, -, d⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩
        · rw [d]; exact i1
        · exact absurd (by rw [c]; decide) g2
        · exact absurd (by rw [c]; decide) g2
        · exact absurd (by rw [c]; rfl) g
  rintro vs s1 ⟨r, rfl, ps', n', P', r1, R, hin⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hc' := R.st.sets.cap
  have er : nw r + 1 = nw (r + 1) := nw_succ (by omega)
  rw [er]
  obtain ⟨m2, c1, c2, c3, c4⟩ := st32_frame (C := C) (m := s1.mem) (a := LVM j) (nw (r + 1)) (by omega) dM
  rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at c2
  refine wp_upd (m := m2) (by exact c1) (wp_pure ⟨r, ps', n', P', rfl, r1, ⟨R.ffi, fun q hq => ?_, R.nn, R.pp, R.ext, ?_⟩, fun l hl => by rw [List.mem_singleton.1 hl]; exact hin⟩)
  · exact (c4 q fun e => hq (.inr (by rw [e]; omega))).trans (R.fr q hq)
  · refine R.st.col hA (by omega) (by omega) c2 c3 c4 (fun l hl e => ?_) fun k hk e => ?_
    · have := LVM_nat hl
      obtain rfl : l = j := by rw [← e] at this; omega
      exact ⟨r1, hj, hin⟩
    · have := LSM_nat hk; rw [← e] at this; omega

/-- The list `j` of levels, in the memory of the level store. -/
structure LsAt (C : Ctx) (m0 : W → W) (A : Atoms) (j off : Nat) (l : List Nat) : Prop where
  w0 : ld32 C m0 (LLA j) = some (nw off)
  w4 : ld32 C m0 (LLA j + 4) = some (nw l.length)
  el : ∀ (i : Nat) x, l[i]? = some x → ld32 C m0 (LEA (off + i)) = some (nw x) ∧ x < A.nl
  den : A.lvls j = l.map A.lvl
  room : off + l.length ≤ 2 ^ 28

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **`fe_ll_pset`.** -/
theorem ll_pset_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hL : LvRep C m0 A) {s : St σ} {ps : Nat → List W} {n P : Nat} (hf : DropOk s.ffi relName)
    (h : PvSt C m0 A s.mem ps n P) {j : Nat} (hj : j < A.nls) (h26 : A.nls ≤ 2 ^ 26) (hz : A.lvls 0 = []) (hl : 0 < j → ∃ off l, LsAt C m0 A j off l) :
    wp (Nm.l_fe_ll_pset C (nw j)) (LvP C m0 A ps n P (A.lvls j) s) X s := by
  have hcL := hL.cap
  have hc := h.sets.cap; have hps := h.sets.pos
  dsimp only [Nm.l_fe_ll_pset, Nm.s_fe_ll_pset]
  refine wp_ite (fun e => wp_pure ?_) fun e => ?_
  · obtain rfl : j = 0 := nw_inj (by omega) (by decide) e
    exact ⟨0, ps, n, P, rfl, hps, .refl h, fun l hl => by rw [hz] at hl; cases hl⟩
  have j0 : 0 < j := Nat.pos_of_ne_zero fun c => e (by rw [c]; rfl)
  have aM := LSM_nat (l := j) (by omega)
  have q8 := align8_toNat (LSM j)
  have dM : C.dom (align8 (LSM j)) = true := hA _ (by omega) (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, ld32 C s.mem (LSM j) = some v := ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left dM]⟩
  refine wp_ev (a := v) (by exact hv) (wp_ite (fun v0 => ?_) fun v0 => ?_)
  case refine_2 =>
    obtain ⟨i, i1, i2, i3, i4⟩ := (h.ls j (by omega) v hv).resolve_left v0
    have : v - 1 = nw i := by
      rw [i3]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
    rw [this]
    exact wp_pure ⟨i, ps, n, P, rfl, i1, .refl h, i4⟩
  obtain ⟨off, l, hr⟩ := hl j0
  have hroom := hr.room
  obtain ⟨p0, p4, -⟩ := LLA_toNat (j := j) (by omega)
  have b0 := align8_toNat (LLA j); have b4 := align8_toNat (LLA j + 4)
  have rd : ∀ {m : W → W} {ps n P}, PvSt C m0 A m ps n P → ∀ q : W, q.toNat % 4 = 0 → 91268055040 ≤ q.toNat → q.toNat < 93415538688 → ld32 C m q = ld32 C m0 q := fun {m ps n P} h q q4 q1 q2 => by
    have := align8_toNat q; exact ld32_congr q4 (h.same _ (by omega) (by omega))
  refine wp_ev (a := nw l.length) (by show ld32 C s.mem _ = _; exact (rd h (LLA j + 4) (by omega) (by omega) (by omega)).trans hr.w4) (wp_retS (wp_seqS ?_))
  refine wp_while (fun vs s' => ∃ i r, i ≤ l.length ∧ vs = [nw r, nw i, nw l.length, v, nw j] ∧ ∃ ps' n' P', r < n' ∧ PvRes C m0 A ps n P s s' ps' n' P' ∧ ∀ x ∈ (l.take i).map A.lvl, LvIn A (ps' r) x) ?_
    ⟨0, 0, Nat.zero_le _, rfl, ps, n, P, hps, ⟨.refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, h⟩, fun x hx => by cases hx⟩
  rintro vs s1 ⟨i, r, hi, rfl, ps1, n1, P1, k1, R1, i1⟩
  have hc1 := R1.st.sets.cap
  refine ⟨_, rfl, fun g => ?_, fun g => ?_⟩
  · have g : ¬ nw i < nw l.length := fun c => by
      simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_true] at g; exact absurd g (by decide)
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at g
    obtain rfl : i = l.length := by omega
    rw [List.take_length, ← hr.den] at i1
    show wp _ _ _ _
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have er : nw r + 1 = nw (r + 1) := nw_succ (by omega)
    rw [er]
    obtain ⟨m2, c1, c2, c3, c4⟩ := st32_frame (C := C) (m := s1.mem) (a := LSM j) (nw (r + 1)) (by omega) dM
    rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at c2
    refine wp_upd (m := m2) (by exact c1) (wp_pure ⟨r, ps1, n1, P1, rfl, k1, ⟨R1.ffi, fun q hq => ?_, R1.nn, R1.pp, R1.ext, ?_⟩, i1⟩)
    · exact (c4 q fun e => hq (.inr (by rw [e]; omega))).trans (R1.fr q hq)
    · refine R1.st.col hA (by omega) (by omega) c2 c3 c4 (fun l hl e => ?_) fun k hk e => ?_
      · have := LVM_nat hl; rw [← e] at this; omega
      · have := LSM_nat hk
        obtain rfl : k = j := by rw [← e] at this; omega
        exact ⟨k1, hj, i1⟩
  have g : nw i < nw l.length := Decidable.byContradiction fun c => by
    simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_false] at g; exact absurd rfl g
  rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at g
  obtain ⟨e1, e2⟩ := hr.el i _ (List.getElem?_eq_getElem g)
  have hE := LEA_toNat (o := off + i) (by omega)
  have hoi : nw off + nw i = nw (off + i) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega)]; omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (a := nw off) (by show ld32 C s1.mem (LLA j) = _; exact (rd R1.st (LLA j) (by omega) (by omega) (by omega)).trans hr.w0) ?_
  rw [hoi]
  refine wp_ev (a := nw l[i]) (by show ld32 C s1.mem (LEA (off + i)) = _; exact (rd R1.st (LEA (off + i)) (by omega) (by omega) (by omega)).trans e1) ?_
  rw [Fd_lvps hctx]
  refine wp_call ((lv_pset_wp hctx hA hX hL l[i] _ ps1 n1 P1 (by exact hf.same R1.ffi) (by exact R1.st) e2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨r2, ps2, n2, P2, rfl, k2, R2, i2⟩
  have i2 := i2 _ (List.mem_singleton_self _)
  have R2 : PvRes C m0 A ps1 n1 P1 s1 s2 ps2 n2 P2 := ⟨R2.ffi, R2.fr, R2.nn, R2.pp, R2.ext, R2.st⟩
  have R12 := R1.trans R2
  have hn2 := R2.nn
  refine wp_popS (wp_seqS (wp_call ((pun_wp (s := s2.dec) hA hX (hf.same R12.ffi) R2.st.sets R2.st.pun (a := r) (b := r2) (by omega) k2).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s3 ⟨r3, ps3, n3, P3, rfl, k3, R3, u1, u2⟩
  have R3 : PvRes C m0 A ps2 n2 P2 s2 s3 ps3 n3 P3 := PuRes.pv ⟨R3.ffi, R3.fr, R3.nn, R3.pp, R3.ext, R3.sets, R3.pun⟩ R2.st
  refine wp_pure ?_
  show wp _ _ _ _
  refine wp_pure ⟨i + 1, r3, g, ?_, ps3, n3, P3, k3, R12.trans R3, fun x hx => ?_⟩
  · have : nw i + 1 = nw (i + 1) := nw_succ (by omega)
    rw [← this]; rfl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [List.take_add_one, List.getElem?_eq_getElem g] at hy
    rcases List.mem_append.1 hy with hy | hy
    · refine (i1 _ (List.mem_map_of_mem hy)).mono ?_
      rw [← R2.ext r k1]; exact u1
    · rw [List.mem_singleton.1 hy]; exact i2.mono u2
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.lv_pset_wp
#print axioms ConPanqueque.Lift.Nd.ll_pset_wp
