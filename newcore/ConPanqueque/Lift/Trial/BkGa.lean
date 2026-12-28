import ConPanqueque.Lift.Trial.BkFr

/-!
# Trial: the keys of the walk and the recorded blocks

`Kx.keyPut`: one more key.  `Kx.Wks.keys`: the state of the walk when only its keys change.  `Kx.allOf`: `ind_all_of`, the
recorded block of a family.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.Lz.lt {x : Kx V G g0 s} {u : W} {us : List Level} (h : x.Lz u us) : u.toNat < 2 ^ 32 := by
  obtain ⟨j, rfl, hj, -⟩ := h
  have := nls_lt x.Q
  rw [nw_toNat (by omega)]; omega

set_option maxHeartbeats 1000000 in
/-- **One more key.** -/
theorem Kx.keyPut (x : Kx V G g0 s) {B : W} {ks : List NestKey} (h : x.Keys B ks) {n : Nat} (hn : n = ks.length) (hB : 293131517952 ≤ B.toNat) (h16 : B.toNat % 16 = 0) (hr : B.toNat + 16 * (n + 1) ≤ 293198626816) {c u d : W} {I : Name} {us : List Level} {ds : List Expr}
    (hc : x.Nm c I) (hu : x.Lz u us) (hd : x.D d (lsE ds)) {e : W} (he : e = B + nw n <<< (4 : Nat)) :
    ∃ m1, ConPanqueque.Lift.st32 C s.mem e c = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (e + 4) u = some m2 ∧ ∃ m3, ConPanqueque.Lift.st32 C m2 (e + 8) d = some m3 ∧ ∃ m4, ConPanqueque.Lift.st32 C m3 (e + 12) 0 = some m4 ∧
      ∃ y : Kx V G g0 (⟨m4, s.clock, s.ffi⟩ : St σ), x.Le x.top (fun q => B.toNat + 16 * n ≤ q.toNat ∧ q.toNat < B.toNat + 16 * n + 16) y ∧ y.top = x.top ∧ y.Keys B (ks ++ [⟨I, us, ds⟩]) := by
  have ee : e.toNat = B.toNat + 16 * n := by rw [he]; exact kyA_nat (b := B) (i := n) (by omega) (by omega)
  have eo : ∀ o : W, o.toNat < 16 → (e + o).toNat = B.toNat + 16 * n + o.toNat := fun o ho => by rw [BitVec.toNat_add, ee]; omega
  have o4 := eo 4 (by decide); have o8 := eo 8 (by decide); have o12 := eo 12 (by decide)
  rw [show (4 : W).toNat = 4 from rfl] at o4; rw [show (8 : W).toNat = 8 from rfl] at o8; rw [show (12 : W).toNat = 12 from rfl] at o12
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun h q => h (congrArg _ q)
  obtain ⟨m1, p1, r1, g1, x1, l1, t1⟩ := x.stp32 (a := e) c (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, r2, g2, x2, l2, t2⟩ := x1.stp32 (a := e + 4) u (by omega) (by omega) (by omega)
  obtain ⟨m3, p3, r3, g3, x3, l3, t3⟩ := x2.stp32 (a := e + 8) d (by omega) (by omega) (by omega)
  obtain ⟨m4, p4, r4, g4, x4, l4, t4⟩ := x3.stp32 (a := e + 12) 0 (by omega) (by omega) (by omega)
  refine ⟨m1, p1, m2, p2, m3, p3, m4, p4, x4, ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : W → Prop, Z = fun q => B.toNat + 16 * n ≤ q.toNat ∧ q.toNat < B.toNat + 16 * n + 16 := ⟨_, rfl⟩
  rw [← hZ]
  have inR : ∀ {a : W}, B.toNat + 16 * n ≤ a.toNat → a.toNat < B.toNat + 16 * n + 16 → ∀ q, q = align8 a → Z q := fun {a} a1 a2 q hq => by subst hq; rw [hZ]; have := align8_toNat a; show _ ∧ _; omega
  have L : x.Le x.top Z x4 := by
    have a1 := (l1 x.top).mono (Nat.le_refl _) (inR (a := e) (by omega) (by omega))
    have a2 := (l2 x.top).mono (Nat.le_refl _) (inR (a := e + 4) (by omega) (by omega))
    have a3 := (l3 x.top).mono (Nat.le_refl _) (inR (a := e + 8) (by omega) (by omega))
    have a4 := (l4 x.top).mono (Nat.le_refl _) (inR (a := e + 12) (by omega) (by omega))
    have r := Nat.le_refl x.top
    exact ((a1.trans a2 r).trans a3 r).trans a4 r
  refine ⟨L, by omega, fun i hi => ?_⟩
  by_cases q : i < ks.length
  · rw [List.getElem_append_left q]
    have ei := kyA_nat (b := B) (i := i) (by omega) (by omega)
    refine (h i q).keep L fun o ho => ?_
    have ho' : o.toNat ≤ 8 ∧ o.toNat % 4 = 0 := by rcases ho with rfl | rfl | rfl <;> decide
    have eq : (kyA B i + o).toNat = B.toNat + 16 * i + o.toNat := by rw [BitVec.toNat_add, ei]; omega
    exact L.half (by omega) (by omega) fun q hq => by rw [hZ] at hq; have := hq.1; have := hq.2; omega
  · have hi' : i = n := by rw [List.length_append, List.length_singleton] at hi; omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simp only [hn, Nat.sub_self, List.getElem_cons_zero]
    rw [← hn]
    refine ⟨c, u, d, ?_, L.nm hc, ?_, L.lz hu, ?_, L.den hd⟩
    · show ld32 C m4 (B + nw i <<< (4 : Nat)) = _
      rw [← he, g4 _ (by omega) (ne (by omega)), g3 _ (by omega) (ne (by omega)), g2 _ (by omega) (ne (by omega)), r1, lo32_small hc.lt]
    · show ld32 C m4 (B + nw i <<< (4 : Nat) + 4) = _
      rw [← he, g4 _ (by omega) (ne (by omega)), g3 _ (by omega) (ne (by omega)), r2, lo32_small hu.lt]
    · show ld32 C m4 (B + nw i <<< (4 : Nat) + 8) = _
      rw [← he, g4 _ (by omega) (ne (by omega)), r3, lo32_small hd.lt32]

/-- Keys whose words stay. -/
theorem Kx.Keys.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {B : W} {ks : List NestKey} (h : x.Keys B ks) (hB : 293131517952 ≤ B.toNat) (h16 : B.toNat % 16 = 0) (hr : B.toNat + 16 * ks.length ≤ 293198626816)
    (hZ : ∀ q, Z q → ¬ (B.toNat ≤ q.toNat ∧ q.toNat < B.toNat + 16 * ks.length)) : y.Keys B ks := fun i hi => by
  have ei := kyA_nat (b := B) (i := i) (by omega) (by omega)
  refine (h i hi).keep hl fun o ho => ?_
  have ho' : o.toNat ≤ 8 ∧ o.toNat % 4 = 0 := by rcases ho with rfl | rfl | rfl <;> decide
  have eq : (kyA B i + o).toNat = B.toNat + 16 * i + o.toNat := by rw [BitVec.toNat_add, ei]; omega
  have := align8_toNat (kyA B i + o)
  exact ld32_congr (by omega) (hl.ps _ (by unfold Pst; omega) fun z => hZ _ z (by omega))

theorem Kx.Keys.take {x : Kx V G g0 s} {B : W} {ks ks' : List NestKey} (h : x.Keys B (ks ++ ks')) : x.Keys B ks := fun i hi => by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-- The words of the keys. -/
def KyZ (q : W) : Prop := (292057776384 ≤ q.toNat ∧ q.toNat < 292057776400) ∨ (293131517952 ≤ q.toNat ∧ q.toNat < 293198626816)

theorem KyZ.wk {t : Nat} {q : W} (h : KyZ q) : WkZ t q := by unfold KyZ at h; unfold WkZ; omega

/-- **The state of the walk when only the keys change.** -/
theorem Kx.Wks.keys {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st st' : NestState} {l l' : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} (hl : x.Le k KyZ y) (hk : x.top ≤ k) (hn : st'.ctorNfs = st.ctorNfs)
    (kc : s'.mem 292057776384 = nw st'.keys.size) (kl : st'.keys.size ≤ 2 ^ 20) (ky : y.Keys 293131517952 st'.keys.toList) (ac : s'.mem 292057776392 = nw l'.length) (al : l'.length ≤ 2 ^ 20) (ak : y.Keys 293165072384 l') (am : ∀ k, k ∈ st'.active ↔ k ∈ l') : y.Wks H st' l' t := by
  have cel : ∀ q : W, Pst q → ¬ KyZ q → s'.mem q = s.mem q := fun q hq hn => hl.ps q hq hn
  obtain ⟨a, n, p1, p2, p3, p4, p5⟩ := h.ph
  have nl := h.nl
  refine ⟨kc, kl, ky, ac, al, ak, am, by rw [hn]; exact (cel _ (by unfold Pst; decide) (by unfold KyZ; decide)).trans h.nc, by rw [hn]; exact nl, fun i hi => ?_, (cel _ (by unfold Pst; decide) (by unfold KyZ; decide)).trans h.tc, h.t8, h.tr,
    ⟨a, n, (cel _ (by unfold Pst; decide) (by unfold KyZ; decide)).trans p1, (cel _ (by unfold Pst; decide) (by unfold KyZ; decide)).trans p2, p3, hl.ts p4 hk, p5⟩⟩
  have hi' : i < st.ctorNfs.size := by rw [← hn]; exact hi
  have eg : st'.ctorNfs[i] = st.ctorNfs[i] := by simp only [hn]
  rw [eg]
  have e := nfA_nat (i := i) (by omega)
  have e8 : (nfA i + 8).toNat = 293198626816 + 32 * i + 8 := by rw [BitVec.toNat_add, e, show (8 : W).toNat = 8 from rfl]; omega
  refine (h.nf i hi').keep hl (hl.frd hk) (fun o o1 o2 => ?_) (cel _ (by unfold Pst; omega) (by unfold KyZ; omega))
  have eo : (nfA i + o).toNat = 293198626816 + 32 * i + o.toNat := by rw [BitVec.toNat_add, e]; omega
  have := align8_toNat (nfA i + o)
  exact ld32_congr (by omega) (cel _ (by unfold Pst; omega) (by unfold KyZ; omega))

/-- **The names `L` lie in the pool of the recorded blocks at `w`.** -/
def Kx.AlL (x : Kx V G g0 s) (w : W) (L : List Name) : Prop := L.length < 2 ^ 26 ∧ ∀ j (h : j < L.length), ∃ v, ld32 C s.mem (w + nw j <<< (2 : Nat)) = some v ∧ x.Nm v L[j] ∧ (293399953408 ≤ w.toNat ∧ w.toNat % 4 = 0 ∧ w.toNat + 4 * L.length ≤ 293668388864)

theorem Kx.Le.alL {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ IaW q) {w : W} {L : List Name} (h : x.AlL w L) : y.AlL w L := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨v, v1, v2, a1, a2, a3⟩ := h.2 j hj
  have ea : (w + nw j <<< (2 : Nat) : W).toNat = w.toNat + 4 * j := ad4_toNat (p := w) (i := j) (by omega)
  have := align8_toNat (w + nw j <<< (2 : Nat) : W)
  exact ⟨v, (ld32_congr (by omega) (hl.ps _ (by unfold Pst; omega) fun z => hZ _ z (.inr (.inr (by omega))))).trans v1, hl.nm v2, a1, a2, a3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`ind_all_of`**: the names of the recorded block; the mates are those of the entry. -/
theorem Kx.allOf (x : Kx V G g0 s) (ha : x.Als) {c : W} {I : Name} (hc : x.Nm c I) {cv : ConstantVal} {caps : IndCaps} (hI : G.env.find? I = some (.indInfo cv caps)) :
    wp (Nm.l_ind_all_of C c) (fun w s' => ∃ (y : Kx V G g0 s') (L : List Name), (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ s'.mem 68719478576 = nw L.length ∧ mates I L = mates I caps.all ∧ y.AlL w L) X s := by
  obtain ⟨j, rfl, hj, rfl⟩ := hc
  obtain ⟨f, h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := h2 j cv caps hj hI
  have hnj : (nw j).toNat = j := nw_toNat (by omega)
  dsimp only [Nm.l_ind_all_of, Nm.s_ind_all_of]
  have r0 : ld64 C s.mem 68719478624 = some (s.mem 68719478624) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  refine wp_ev r0 (wp_retS ?_)
  obtain ⟨v, hv⟩ : ∃ v, v = (if s.mem 68719478624 = 0 then 0 else f (nw j)) := ⟨_, rfl⟩
  rw [← hv] at h3
  refine wp_seqS (wp.imp (Q := fun r s1 => r = SR.norm [v, nw j] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ (fun r s1 h => ?_) fun _ _ _ q => q)
  · refine wp_ite (fun e => wp_pure ⟨by rw [hv, ite_eq_left e], rfl, rfl⟩) fun e => ?_
    refine wp_call ((T64.tab_get_wp (s := s.dec) (iaLay G.hA) (h1.resolve_left e) (fun e => h4 (by have := congrArg BitVec.toNat e; rw [hnj] at this; exact this))).imp (fun w s2 ⟨e1, e2, e3⟩ => wp_pure ⟨by rw [hv, ite_eq_right e, e1], e2, e3⟩) fun _ _ _ x => wp_throw x)
  obtain ⟨rfl, m1, m2⟩ := h

  have hxy : ∀ k Z, x.Le k Z (x.still m1 m2) := fun _ _ => x.le_still m1 m2
  show wp _ _ _ _
  refine wp_ite (fun e => ?_) fun e => ?_
  · have e : v = 0 := e
    obtain ⟨p, z, z1, z2⟩ := (x.still m1 m2).rcel (a := 68719478576) 0 (by decide) (by decide)
    refine wp_upd p (wp_pure ⟨z, [], fun k => (hxy k NoW).trans (z1 k) (Nat.le_refl _), z2, upd1_self s1.mem 68719478576 0, ?_, by decide, fun j hj => absurd hj (Nat.not_lt_zero _)⟩)
    rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
    · rw [h3]; rfl
    · exact absurd e h3
  · have e : v ≠ 0 := e
    obtain ⟨-, o, rfl, o1, o2, o3⟩ := h3.resolve_left fun h => e h.1
    rw [← m1] at o2 o3
    refine wp_ev o2 ?_
    obtain ⟨p, z, z1, z2⟩ := (x.still m1 m2).rcel (a := 68719478576) (nw caps.all.length) (by decide) (by decide)
    refine wp_upd p (wp_pure ⟨z, caps.all, fun k => (hxy k NoW).trans (z1 k) (Nat.le_refl _), z2, upd1_self s1.mem 68719478576 _, rfl, by omega, fun i hi => ?_⟩)
    obtain ⟨w, w1, w2⟩ := o3 i hi
    have a4 : (4 : W).toNat = 4 := rfl
    have e1 : (293399953408 + nw o <<< (2 : Nat) + 4 : W) = 293399953408 + nw (o + 1) <<< (2 : Nat) := by
      refine BitVec.eq_of_toNat_eq ?_
      unfold nw
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have e2 : (293399953408 + nw (o + 1) <<< (2 : Nat) + nw i <<< (2 : Nat) : W) = 293399953408 + nw (o + 1 + i) <<< (2 : Nat) := by
      refine BitVec.eq_of_toNat_eq ?_
      unfold nw
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have e3 : (293399953408 + nw (o + 1) <<< (2 : Nat) : W).toNat = 293399953408 + 4 * (o + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293399953408 : W).toNat = 293399953408 from rfl]; omega
    have hld : ld32 C (upd1 s1.mem 68719478576 (nw caps.all.length)) (293399953408 + nw (o + 1 + i) <<< (2 : Nat)) = some w := by
      have a1 : (293399953408 + nw (o + 1 + i) <<< (2 : Nat) : W).toNat = 293399953408 + 4 * (o + 1 + i) := by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293399953408 : W).toNat = 293399953408 from rfl]; omega
      have := align8_toNat (293399953408 + nw (o + 1 + i) <<< (2 : Nat) : W)
      exact (ld32_congr (by omega) ((z1 0).ps _ (by unfold Pst; omega) id)).trans w1
    show ∃ v, ld32 C (upd1 s1.mem 68719478576 (nw caps.all.length)) (293399953408 + nw o <<< (2 : Nat) + 4 + nw i <<< (2 : Nat)) = some v ∧ _
    rw [e1, e2]
    refine ⟨w, hld, (z1 0).nm ((hxy 0 NoW).nm w2), ?_⟩
    show 293399953408 ≤ (293399953408 + nw o <<< (2 : Nat) + 4 : W).toNat ∧ (293399953408 + nw o <<< (2 : Nat) + 4 : W).toNat % 4 = 0 ∧ (293399953408 + nw o <<< (2 : Nat) + 4 : W).toNat + _ ≤ _
    rw [e1]; omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.keyPut
#print axioms ConPanqueque.Lift.Front.Kx.Wks.keys
#print axioms ConPanqueque.Lift.Front.Kx.allOf
