import ConPanqueque.Lift.Checker.Boot
import ConPanqueque.Lift.Checker.ShDrop
import ConPanqueque.Lift.Checker.ShPerm

/-!
# `sc_init`: the core on shared terms at its start

**`sc_init_wp`**: in a memory where nothing was written of the words of the core (`CoreW`), `sc_init` makes its five tables, writes its cells and empties its stores (`sk_reset`).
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
    CoreI C Env.empty m A (2 ^ 31 + 1) := by
  have z' : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → ¬ RkA k → k ≠ 68720001024 → k ≠ 68720001104 → m (nw k) = 0 := fun k h1 h2 h3 h4 h5 h6 => (r.off k h1 h4).trans (z k h1 h2 h3 h4 h5 h6)
  have w1 : ∀ i, i < 8192 → m (nw (242665652224 + 16 * i + 8)) = 0 := fun i hi => z' _ (by omega) (by omega) (by unfold CoreW; omega) (by unfold RkA; omega) (by omega) (by omega)
  refine ⟨Env.empty, m, ⟨fun _ => none, A, N1 + 1, N3 + 1, [], fun _ => none, 1⟩, N0 + 1, ?_, fun _ _ => rfl, NM.EnvLeT.refl _, .refl _, Nat.le_refl _, fun _ _ _ q => nomatch q⟩
  exact {
    old := trivial
    perm := (fun _ _ q => nomatch q)
    rows := ⟨(fun _ _ q => nomatch q), fun n h1 h2 => absurd h2 (Nat.not_lt.2 h1), fun n h1 h2 => absurd h2 (Nat.not_lt.2 h1), fun n h1 h2 => absurd h2 (Nat.not_lt.2 h1), (by decide : N0 < N0 + 1 ∧ N0 + 1 ≤ N1), (by decide : N1 < N1 + 1 ∧ N1 + 1 ≤ N3), (by decide : N3 < N3 + 1 ∧ N3 + 1 ≤ NE), (fun _ _ q => nomatch q), (fun _ _ q => nomatch q)⟩
    nk := r.nk
    nn := r.nn
    cells := ⟨(fun _ _ q => nomatch q), fun n h1 h2 _ => ⟨z' _ (by unfold col; omega) (by unfold col; omega) (by unfold col CoreW; omega) (by unfold col RkA; omega) (by unfold col; omega) (by unfold col; omega),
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
      rw [Sh.nw64 (by omega), show (0 : W).toNat = 0 from rfl] at this; omega⟩ }

set_option maxRecDepth 8000 in
/-- **`sc_init`.** -/
theorem sc_init_wp (hA : DomAll C) {s : St σ} (hv : Virgin s.mem 227903799296) (hz : ∀ k, k < 2 ^ 64 → k % 8 = 0 → CoreW k → s.mem (nw k) = 0) (hf : DropOk s.ffi relName) (hh : KeepOk s.ffi hugeName) {Q : W → St σ → Prop}
    (hK : ∀ s', SameF s.ffi s'.ffi → (∀ A, CoreI C Env.empty s'.mem A (2 ^ 31 + 1)) → (∀ q : W, ¬ ScW q → q ≠ TABP → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_sc_init C) Q X s := by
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
  refine wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide))
    (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) (wp_st64 (hR.glob _ (by decide) (by decide) (by decide)) ?_)))))
  generalize hm6 : upd1 _ _ _ = m6
  have e6 : ∀ k, k < 2 ^ 64 → m6 (nw k) = if k = 68720001088 then nw 47 else if k = 68720001152 then nw 46 else if k = 68720001136 then 0 else if k = 68720001120 then 0 else if k = 68720001104 then 1 else if k = 68720001024 then 1 else s5.mem (nw k) := fun k hk => by
    rw [← hm6]
    refine (upd_nw (a := 68720001088) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001152) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001136) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001120) _ _ (by decide) hk).trans ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => (upd_nw (a := 68720001104) _ _ (by decide) hk).trans ?_
    exact ite_congr rfl (fun _ => rfl) fun _ => upd_nw (a := 68720001024) _ _ (by decide) hk
  clear hm6
  refine T64.seq_call ?_
  rw [sk_reset_eq]
  have e1136 : m6 (nw 68720001136) = 0 := e6 _ (by decide)
  refine wp_ev (a := 0) ((ld64_nw hC (k := 68720001136) (by decide) (by decide) (by decide)).trans (congrArg some e1136)) (wp_retS (wp_seqS ?_))
  unfold skR1
  rw [show (246960619520 + (0 : W) <<< (3 : Nat) : W) = 246960619520 from by decide]
  refine wp_popS (wp_seqS (wp_while (fun vs s' => vs = [246960619520, 246960619520] ∧ s'.mem = m6 ∧ s'.ffi = s5.ffi) ?_ ⟨rfl, rfl, rfl⟩))
  rintro _ s6 ⟨rfl, q6, p6⟩
  refine ⟨0, rfl, fun _ => ?_, fun q => absurd rfl q⟩
  refine wp_upd (st64_nw hC (k := 68720001136) 0 (by decide) (by decide) (by decide)) (wp_pure ?_)
  rw [q6]
  have e7 : ∀ k, k < 2 ^ 64 → upd1 m6 (nw 68720001136) 0 (nw k) = m6 (nw k) := fun k hk => by
    rw [upd_nw _ _ (by decide) hk]
    split
    · rename_i c; rw [c, e1136]
    · rfl
  generalize upd1 m6 (nw 68720001136) 0 = m7 at e7
  have mp : ∀ t ∈ scNT, ∀ k, (t.d.toNat ≤ k ∧ k < t.d.toNat + 64) ∨ (227903799296 ≤ k ∧ k < 237567475712) → k < 2 ^ 64 → m7 (nw k) = s5.mem (nw k) := fun t ht k hk h6 => by
    have := scNT_num t ht
    rw [e7 k h6, e6 k h6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have tb : ∀ t ∈ scNT, T64.Map64 C m7 t.d t.p t.cap fun _ => 0 := fun t ht => by
    have hg : t.Good ∧ t.sh = 4 ∧ 227903799296 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 237567475712 := by revert t; decide
    have q := (h5.fresh t ht).frame hR (m' := m7) hg.1 fun a ha => by
      rw [← nw_self a]; exact mp t ht _ (by omega) a.isLt
    unfold Start.Fresh' Start.Fresh at q
    rw [hg.2.1] at q; exact q
  refine (skR2_wp (s := ⟨m7, s6.clock, s6.ffi⟩) hC (by rw [p6]; exact hf.same h5.same) ⟨18, by decide, by decide, (e7 _ (by decide)).trans (e6 _ (by decide))⟩ ⟨17, by decide, by decide, (e7 _ (by decide)).trans (e6 _ (by decide))⟩ ⟨_, tb nSCL (by decide)⟩
    ⟨⟨_, tb nSCP (by decide), trivial⟩, ⟨_, tb nSCE (by decide), trivial⟩, ⟨_, tb nSCF (by decide), trivial⟩, ⟨_, tb nSCK (by decide), trivial⟩⟩).imp ?_ fun _ _ _ x => x
  rintro _ s8 ⟨rfl, f8, r⟩
  have f8 : SameF s.ffi s8.ffi := h5.same.trans (by rw [← p6]; exact f8)
  have hco : ∀ A, CoreI C Env.empty s8.mem A (2 ^ 31 + 1) := fun A => core_start A r (fun k k1 k2 k3 k4 k5 k6 => by
      unfold RkA at k4; unfold CoreW at k3
      show m7 (nw k) = 0
      rw [e7 k k1, e6 k k1]
      refine (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ?_)
      split
      · rfl
      split
      · rfl
      rw [o5 _ (ne_of_toNat (by rw [Sh.nw64 k1]; show k ≠ 68719476832; omega)) (by rw [Sh.nw64 k1]; omega)]
      exact hz k k1 k2 (by unfold CoreW; omega)) ((e7 _ (by decide)).trans (e6 _ (by decide)))
  have out : ∀ q : W, ¬ ScW q → q ≠ TABP → s8.mem q = s.mem q := fun q q1 q2 => by
    have k1 := q.isLt
    have q3 := q1
    unfold ScW at q1
    refine Eq.trans ?_ (o5 q q2 (by omega))
    rw [← nw_self q]
    refine (r.off _ k1 (by unfold RkA; omega)).trans ((e7 _ k1).trans ((e6 _ k1).trans ?_))
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hm : ∀ {a l : W}, 2 ^ 30 ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + l.toNat ≤ 335007449088 → MapB C a l.toNat := fun h => DomAll.map hA h.1 h.2.1 h.2.2
  refine wp_seqS (wp_call_keep (hh.same f8) (MapB.zero C 0) (hm (by decide)) fun _ g1 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same (f8.trans g1)) (MapB.zero C 0) (hm (by decide)) fun _ g2 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same ((f8.trans g1).trans g2)) (MapB.zero C 0) (hm (by decide)) fun _ g3 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same (((f8.trans g1).trans g2).trans g3)) (MapB.zero C 0) (hm (by decide)) fun _ g4 => wp_pure ?_)
  refine wp_seqS (wp_call_keep (hh.same ((((f8.trans g1).trans g2).trans g3).trans g4)) (MapB.zero C 0) (hm (by decide)) fun _ g5 => wp_pure ?_)
  exact wp_pure (hK _ ((((f8.trans g1).trans g2).trans g3).trans (g4.trans g5)) hco out)

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.sc_init_wp
