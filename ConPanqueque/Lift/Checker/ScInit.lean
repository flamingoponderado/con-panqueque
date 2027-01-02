import ConPanqueque.Lift.Checker.Boot
import ConPanqueque.Lift.Checker.ShDrop
import ConPanqueque.Lift.Checker.ShPerm

/-!
# `sc_init`: the core on shared terms at its start

**`sc_init_wp`**: in a memory where nothing was written of the words of the core (`CoreW`), `sc_init` makes its five tables, and writes its cells; its stores are empty, because nothing was written there.
After it the invariant between two declarations (`CoreI`) holds for the empty environment: there is no shared term yet.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt ConPanqueque.Lift.Lit
open ConPanqueque.Lift.Sh
open ConLeche (Env)
open NM.L2 (Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def nSCL : NT := ⟨68720001280, 227903799296, 25, 4⟩
def nSCP : NT := ⟨68720001344, 228977541120, 26, 4⟩
def nSCE : NT := ⟨68720001408, 231125024768, 26, 4⟩
def nSCF : NT := ⟨68720001472, 233272508416, 26, 4⟩
def nSCK : NT := ⟨68720001536, 235419992064, 26, 4⟩
def scNT : List NT := [nSCK, nSCF, nSCE, nSCP, nSCL]

theorem scNT_num : ∀ t ∈ scNT, 68720001280 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68720001600 := by decide

/-- A part of the memory that may be announced to `@huge`. -/
theorem DomAll.map (hA : DomAll C) {a l : W} (h1 : 2 ^ 30 ≤ a.toNat) (h2 : a.toNat % 8 = 0) (h3 : a.toNat + l.toNat ≤ 335007449088) : MapB C a l.toNat :=
  ⟨by omega, fun x x1 x2 => by have := align8_toNat x; exact hA _ (by omega) (by omega) (by omega)⟩

/-- **Nothing is known yet**: the invariant of the core with no term in it. -/
theorem core_start {m7 m : W → W} (A : Atoms) (r : RsK C m7 m) (z : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → ¬ RkA k → k ≠ 68720001024 → k ≠ 68720001104 → m7 (nw k) = 0) (gn : m7 (nw 68720001104) = 1) :
    CoreI C Env.empty m A (2 ^ 31 + 16) := by
  have z' : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → ¬ RkA k → k ≠ 68720001024 → k ≠ 68720001104 → m (nw k) = 0 := fun k h1 h2 h3 h4 h5 h6 => (r.off k h1 h4).trans (z k h1 h2 h3 h4 h5 h6)
  have w1 : ∀ i, i < 8192 → m (nw (242665652224 + 16 * i + 8)) = 0 := fun i hi => z' _ (by omega) (by omega) (by unfold CoreW; omega) (by unfold RkA; omega) (by omega) (by omega)
  refine ⟨Env.empty, m, ⟨fun _ => none, A, N1 + 16, N3 + 16, [], fun _ => none, 1⟩, N0 + 16, ?_, fun _ _ => rfl, NM.EnvLeT.refl _, .refl _, Nat.le_refl _, fun _ _ _ q => nomatch q⟩
  exact {
    old := trivial
    perm := (fun _ _ q => nomatch q)
    rows := ⟨(fun _ _ q => nomatch q), fun n h1 h2 h3 => absurd (show N0 < n ∧ n < N0 + 16 ∧ n % 16 = 0 from ⟨h1, h2, h3⟩) (by omega), fun n h1 h2 h3 => absurd (show N1 < n ∧ n < N1 + 16 ∧ n % 16 = 0 from ⟨h1, h2, h3⟩) (by omega), fun n h1 h2 h3 => absurd (show N3 < n ∧ n < N3 + 16 ∧ n % 16 = 0 from ⟨h1, h2, h3⟩) (by omega), (by decide : N0 < N0 + 16 ∧ N0 + 16 ≤ N1), (by decide : N1 < N1 + 16 ∧ N1 + 16 ≤ N3), (by decide : N3 < N3 + 16 ∧ N3 + 16 ≤ NE), (fun _ _ q => nomatch q), ⟨(fun _ _ q => nomatch q), (by decide : (2147483648 + 16) % 16 = 0), (by decide : (4026531840 + 16) % 16 = 0), (by decide : (4160749568 + 16) % 16 = 0)⟩, (fun _ _ q => nomatch q)⟩
    nk := r.nk
    nn := r.nn
    cells := ⟨(fun _ _ q => nomatch q), fun n h1 h2 _ _ => ⟨z' _ (by unfold col; omega) (by unfold col; omega) (by unfold col CoreW; omega) (by unfold col RkA; omega) (by unfold col; omega) (by unfold col; omega),
      z' _ (by unfold col; omega) (by unfold col; omega) (by unfold col CoreW; omega) (by unfold col RkA; omega) (by unfold col; omega) (by unfold col; omega)⟩⟩
    hk := r.hk
    hn := r.hn
    walks := ⟨⟨(r.off _ (by decide) (by unfold RkA; decide)).trans gn, by show 1 < 4294967280; decide⟩, fun _ _ => rfl, fun i hi => ⟨by rw [w1 i hi]; exact Nat.zero_le _, (fun _ q => nomatch q)⟩⟩
    facts := r.tb.facts (by
      obtain ⟨f, q1, q2⟩ := r.scl
      exact ⟨f, q1, fun _ _ _ _ c => absurd (q2 _) c⟩)
    opn := ⟨⟨z' _ (by decide) (by decide) (by unfold CoreW; decide) (by unfold RkA; decide) (by decide) (by decide), Nat.zero_le _⟩, (fun _ _ q => nomatch q), (fun _ _ q => nomatch q)⟩
    log := by
      have e : m (nw 68720001136) = 0 := z' _ (by decide) (by decide) (by unfold CoreW; decide) (by unfold RkA; decide) (by decide) (by decide)
      exact ⟨by rw [e]; decide, fun i hi => by rw [e] at hi; exact absurd hi (Nat.not_lt_zero _)⟩
    gch := ⟨fun i hi => .inl (r.gc i hi)⟩
    lch := ⟨fun i hi l j h1 h2 h3 h4 => by
      rw [z' (240786604032 + 16 * i) (by omega) (by omega) (by unfold CoreW; omega) (by unfold RkA; omega) (by omega) (by omega)] at h4
      have := congrArg BitVec.toNat h4
      rw [Sh.nw64 (by omega), show (0 : W).toNat = 0 from rfl] at this; omega⟩
    rwm := ⟨rfl, fun _ _ q => nomatch q⟩
    sld := ⟨fun i hi e j h1 h2 h3 h4 => by
      rw [r.sl i hi] at h4
      have := congrArg BitVec.toNat h4
      rw [Sh.nw64 (by omega), show (0 : W).toNat = 0 from rfl] at this; omega⟩ }

set_option maxRecDepth 8000 in
/-- **`sc_init`.** -/
theorem sc_init_wp (hA : DomAll C) {s : St σ} (hv : Virgin s.mem 227903799296) (hz : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → s.mem (nw k) = 0) (hf : DropOk s.ffi relName) (hh : KeepOk s.ffi hugeName) {Q : W → St σ → Prop}
    (hK : ∀ s', SameF s.ffi s'.ffi → (∀ A, CoreI C Env.empty s'.mem A (2 ^ 31 + 16)) → (∀ q : W, ¬ ScW q → q ≠ TABP → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_sc_init C) Q X s := by
  have hR := DomAll.reg hA
  have hC : Dm C := Dm.of hA
  dsimp only [Nm.l_sc_init, Nm.s_sc_init]
  have h0 : Made C s.mem s.ffi nSCL.p [] s := ⟨SameF.refl _, hv, (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  refine wp_retS ?_
  refine h0.new hR nSCL 12 nSCP.p (by decide) fun s1 h1 => ?_
  refine h1.new hR nSCP 12 nSCE.p (by decide) fun s2 h2 => ?_
  refine h2.new hR nSCE 12 nSCF.p (by decide) fun s3 h3 => ?_
  refine h3.new hR nSCF 12 nSCK.p (by decide) fun s4 h4 => ?_
  refine h4.new hR nSCK 12 237567475712 (by decide) fun s5 h5 => ?_
  have o5 : ∀ q : W, q ≠ TABP → ¬ (68720001280 ≤ q.toNat ∧ q.toNat < 68720001600) → s5.mem q = s.mem q := fun q q1 q2 => h5.out q q1 fun t ht c => by have := scNT_num t ht; omega
  refine wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) ?_)))))))))
  generalize hm6 : upd1 _ _ _ = m6
  have e6 : ∀ k, k < 2 ^ 64 → m6 (nw k) = if k = 68720001096 then nw (N3 + 49152) else if k = 68720001080 then nw (N3 + 16) else if k = 68720001160 then nw (N1 + 49152) else if k = 68720001144 then nw (N1 + 16) else if k = 68720001088 then nw 52 else if k = 68720001152 then nw 52 else if k = 68720001136 then 0 else if k = 68720001120 then 0 else if k = 68720001104 then 1 else if k = 68720001024 then 1 else s5.mem (nw k) := fun k hk => by
    rw [← hm6]
    refine (upd_nw (a := 68720001096) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001080) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001160) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001144) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001088) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001152) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001136) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001120) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001104) _ _ (by decide) hk).trans ?_
    exact ite_congr rfl (fun _ => rfl) fun _ => upd_nw (a := 68720001024) _ _ (by decide) hk
  clear hm6
  have mp : ∀ t ∈ scNT, ∀ k, (t.d.toNat ≤ k ∧ k < t.d.toNat + 64) ∨ (227903799296 ≤ k ∧ k < 237567475712) → k < 2 ^ 64 → m6 (nw k) = s5.mem (nw k) := fun t ht k hk h6 => by
    have := scNT_num t ht
    rw [e6 k h6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have tb : ∀ t ∈ scNT, T64.Map64 C m6 t.d t.p t.cap fun _ => 0 := fun t ht => by
    have hg : t.Good ∧ t.sh = 4 ∧ 227903799296 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 237567475712 := by revert t; decide
    have q := (h5.fresh t ht).frame hR (m' := m6) hg.1 fun a ha => by
      rw [← nw_self a]; exact mp t ht _ (by omega) a.isLt
    unfold Start.Fresh' Start.Fresh at q
    rw [hg.2.1] at q; exact q
  -- what the program has not written is zero
  have z6 : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → ¬ (68720001280 ≤ k ∧ k < 68720001600) → k ∉ [68720001024, 68720001080, 68720001088, 68720001096, 68720001104, 68720001144, 68720001152, 68720001160] → m6 (nw k) = 0 := fun k k1 k2 k3 k4 k5 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at k5
    have k3' := k3
    unfold CoreW at k3
    rw [e6 k k1]
    refine (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ?_)))))
    split
    · rfl
    split
    · rfl
    rw [ite_eq_right (by omega), ite_eq_right (by omega), o5 _ (ne_of_toNat (by rw [Sh.nw64 k1]; show k ≠ 68719476832; omega)) (by rw [Sh.nw64 k1]; omega)]
    exact hz k k1 k2 k3'
  have zf : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → 68720001600 ≤ k ∨ k < 68720001024 → m6 (nw k) = 0 := fun k k1 k2 k3 k4 => z6 k k1 k2 k3 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  have r : RsK C m6 m6 := {
    nk := e6 68720001144 (by decide)
    nn := e6 68720001080 (by decide)
    hk := ⟨12, by decide, by decide, e6 68720001152 (by decide), fun j hj => .inl (by
      have hj : j < 4096 := hj
      exact Sh.rd_zero (zf _ (by omega) (by omega) (by unfold CoreW; omega) (by omega)) (by omega))⟩
    hn := ⟨12, by decide, by decide, e6 68720001088 (by decide), fun j hj => .inl (by
      have hj : j < 4096 := hj
      exact Sh.rd_zero (zf _ (by omega) (by omega) (by unfold CoreW; omega) (by omega)) (by omega))⟩
    gc := fun i hi => Sh.rd_zero (zf _ (by omega) (by omega) (by unfold CoreW; omega) (by omega)) (by omega)
    sl := fun i hi => zf _ (by omega) (by omega) (by unfold CoreW; omega) (by omega)
    scl := ⟨_, tb nSCL (by decide), fun _ => rfl⟩
    tb := ⟨⟨_, tb nSCP (by decide), fun _ => rfl⟩, ⟨_, tb nSCE (by decide), fun _ => rfl⟩, ⟨_, tb nSCF (by decide), fun _ => rfl⟩, ⟨_, tb nSCK (by decide), fun _ => rfl⟩⟩
    off := fun _ _ _ => rfl }
  have f8 : SameF s.ffi s5.ffi := h5.same
  have hco : ∀ A, CoreI C Env.empty m6 A (2 ^ 31 + 16) := fun A => core_start A r (fun k k1 k2 k3 k4 k5 k6 => by
    unfold RkA at k4
    exact z6 k k1 k2 k3 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)) (e6 68720001104 (by decide))
  have out : ∀ q : W, ¬ ScW q → q ≠ TABP → m6 q = s.mem q := fun q q1 q2 => by
    have k1 := q.isLt
    unfold ScW at q1
    refine Eq.trans ?_ (o5 q q2 (by omega))
    rw [← nw_self q]
    refine (e6 _ k1).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hm : ∀ {a l : W}, 2 ^ 30 ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + l.toNat ≤ 335007449088 → MapB C a l.toNat := fun h => DomAll.map hA h.1 h.2.1 h.2.2
  refine wp_seqS (wp_call_keep (hh.same f8) (MapB.zero C 0) (hm (by decide)) fun _ g1 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same (f8.trans g1)) (MapB.zero C 0) (hm (by decide)) fun _ g2 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same ((f8.trans g1).trans g2)) (MapB.zero C 0) (hm (by decide)) fun _ g3 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same (((f8.trans g1).trans g2).trans g3)) (MapB.zero C 0) (hm (by decide)) fun _ g4 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same ((((f8.trans g1).trans g2).trans g3).trans g4)) (MapB.zero C 0) (hm (by decide)) fun _ g5 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same (((((f8.trans g1).trans g2).trans g3).trans g4).trans g5)) (MapB.zero C 0) (hm (by decide)) fun _ g6 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same ((((((f8.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6)) (MapB.zero C 0) (hm (by decide)) fun _ g7 => wp_pure ?_)
  exact wp_pure (hK _ ((((((f8.trans g1).trans g2).trans g3).trans g4).trans g5).trans (g6.trans g7)) hco out)

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.sc_init_wp
