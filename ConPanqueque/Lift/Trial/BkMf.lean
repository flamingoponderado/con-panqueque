import ConPanqueque.Lift.Trial.BkMa
import ConPanqueque.Lift.Trial.BkKw

/-!
# Trial: `ind_member_flags`, `ind_large_ok`

**`Kx.Phb.memFlags`**: an accepting run of `ind_member_flags` is `memberFlagsCheck`.  **`Kx.Phb.largeOk`**: the answer of `ind_large_ok` allows a large eliminator.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_large_ok (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 108, 97, 114, 103, 101, 95, 111, 107]) [a] = Nm.l_ind_large_ok C a := by unfold Fd; rw [Nm.F_ind_large_ok hctx]; rfl

/-- One bit of a word. -/
theorem bitK {w m : W} (k : Nat) (h : BitVec.twoPow 64 k = m) (h0 : m ≠ 0) : (w &&& m = 0 ↔ w.getLsbD k = false) := by
  subst h
  rw [BitVec.and_twoPow]
  cases w.getLsbD k
  · simp
  · simp only [ite_true, Bool.true_eq_false, iff_false]; exact h0

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level}

/-- The constructors of a member. -/
theorem BlE.mbr_ctors (B : BlE) (ns : List Nat) {i : Nat} (hi : i < B.tys.length) (t : Expr) : (B.mbr ns i t).ctors = (gpu B.gm B.cts.length i).map B.ctv := by rw [← BlE.grp_eq hi]; rfl

/-- **The only constructor of a member**, and its number of fields. -/
theorem Kx.Phb.ctor1 {x : Kx V G g0 s} (h : x.Phb pl B ns) {i : Nat} (hi : i < B.tys.length) (a1 : (gpu B.gm B.cts.length i).length = 1) :
    ∃ j, gpu B.gm B.cts.length i = [j] ∧ ld32 C s.mem (plP (pl + gpo B.gm B.cts.length i)) = some (nw j) ∧ ld32 C s.mem (rwC j + 8) = some (nw (B.ctv j).2) ∧ (B.ctv j).2 < 1073741824 := by
  have h0 : 0 < (gpu B.gm B.cts.length i).length := by omega
  have hr := h.pg i hi 0 h0
  obtain ⟨j, hj⟩ : ∃ j, gpu B.gm B.cts.length i = [j] := List.length_eq_one_iff.1 a1
  have hjc : j < B.cts.length := List.mem_range.1 (List.mem_filter.1 (show j ∈ gpu B.gm B.cts.length i by rw [hj]; exact List.mem_singleton.2 rfl)).1
  have ej : (gpu B.gm B.cts.length i)[0] = j := by simp [hj]
  rw [ej, Nat.add_zero] at hr
  obtain ⟨n1, n2⟩ := (h.tab.ct j hjc).nf
  have en : (B.ctv j).2 = B.cts[j].nf := by show (B.cts.getD j default).nf = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc]; rfl
  exact ⟨j, hj, hr, by rw [en]; exact n1, by rw [en]; exact n2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_member_flags`** is `memberFlagsCheck`. -/
theorem Kx.Phb.memFlags {x : Kx V G g0 s} (h : x.Phb pl B ns) {i : Nat} (hi : i < B.tys.length) {f : IndFlags} (hf : B.tys[i].fl = some f) {ir : Bool} (hir : s.mem 292057776248 = if ir = true then 1 else 0)
    (hp : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) (cv : List Expr) (t : Expr) :
    wp (Nm.l_ind_member_flags C (nw i)) (x.Rd fun _ => memberFlagsCheck ((B.shc ns cv).withSort s0) ir i (B.mbr ns i t) f = .ok ()) X s := by
  have hnt := h.tab.ntl
  have hnc := h.tab.ncl
  have hil := h.il i hi
  have dm : ∀ (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s.mem a = some (s.mem a) := fun a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hgl : (gpu B.gm B.cts.length i).length ≤ 65536 := by
    have : (gpu B.gm B.cts.length i).length ≤ (List.range B.cts.length).length := List.length_filter_le _ _
    rw [List.length_range] at this; omega
  obtain ⟨w, w1, w2⟩ := (h.tab.ty i hi).fl
  obtain ⟨⟨f0, f1⟩, ⟨f2, f3⟩, f4⟩ := FlW.and31 (w2 f hf)
  generalize hL : (gpu B.gm B.cts.length i).length = L at *
  dsimp only [Nm.l_ind_member_flags, Nm.s_ind_member_flags]
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw L) ((h.ln i hi).trans (congrArg (fun k => some (nw k)) hL)) (wp_retS (wp_seqS ?_)))
  generalize w &&& 31 = w at *
  refine (?_ : wp _ (fun r s1 => (r = .norm [nw L, w, nw i] ∧ s1 = s) ∧ (f.isK = true → i = 0 ∧ B.tys.length = 1 ∧ Level.isEquiv s0 .zero = true ∧ ∃ j, gpu B.gm B.cts.length i = [j] ∧ (B.ctv j).2 = 0)) X s).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, fun e => ?_⟩) fun _ => ?_
    · have := (bitK 1 (by decide) (by decide)).1 q
      rw [f1, e] at this; exact absurd this (by decide)
    refine wp_ite (fun q0 => ?_) fun _ => wp_throw (G.hE _ _)
    refine wp_ev (a := nw B.tys.length) ((dm _ (by decide)).trans (congrArg some h.tab.nt)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => ?_)
    refine wp_ev ((dm _ (by decide)).trans (congrArg some hp)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q3 => ?_)
    have a0 : i = 0 := (nwZ (by omega)).1 q0
    have a1 : B.tys.length = 1 := nwInj (b := 1) (by omega) (by decide) (Classical.not_not.1 q1)
    have a2 : Level.isEquiv s0 .zero = true := Classical.byContradiction fun e => q2 (ite_eq_right e)
    have a3 : L = 1 := nwInj (b := 1) (by omega) (by decide) (Classical.not_not.1 q3)
    obtain ⟨j, j1, j2, j3, j4⟩ := h.ctor1 hi (hL.trans a3)
    refine wp_ev (h.of i hi) (wp_ev (by exact j2) (wp_ev (by exact j3) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q4 => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ⟨a0, a1, a2, j, j1, (nwZ (by omega)).1 (Classical.not_not.1 q4)⟩⟩)))
  rintro _ s1 ⟨⟨rfl, rfl⟩, k1⟩
  refine show wp _ _ _ _ from wp_seqS ?_
  refine (?_ : wp _ (fun r s2 => (r = .norm [nw L, w, nw i] ∧ s2 = s1) ∧ (f.hasProjections = true → L = 1 ∧ ns.getD i 0 = 0 ∧ f.isImpredicative = false)) X s1).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, fun e => ?_⟩) fun _ => ?_
    · have := (bitK 2 (by decide) (by decide)).1 q
      rw [show ([nw L, w, nw i].getD 1 0).getLsbD 2 = f.hasProjections from f2, e] at this; exact absurd this (by decide)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_ev (h.ix i hi) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => wp_ite (fun q3 => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ⟨?_, ?_, ?_⟩⟩) fun _ => wp_throw (G.hE _ _))
    · exact nwInj (b := 1) (by omega) (by decide) (Classical.not_not.1 q1)
    · exact (nwZ (by omega)).1 (Classical.not_not.1 q2)
    · rw [← f0]; exact (bitK 0 (by decide) (by decide)).1 q3
  rintro _ s2 ⟨⟨rfl, rfl⟩, k2⟩
  refine show wp _ _ _ _ from wp_seqS ?_
  refine (?_ : wp _ (fun r s3 => (r = .norm [nw L, w, nw i] ∧ s3 = s2) ∧ (f.hasEta = true → f.hasProjections = true ∧ ir = false)) X s2).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, fun e => ?_⟩) fun _ => ?_
    · have := (bitK 3 (by decide) (by decide)).1 q
      rw [show ([nw L, w, nw i].getD 1 0).getLsbD 3 = f.hasEta from f3, e] at this; exact absurd this (by decide)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_ev ((dm _ (by decide)).trans (congrArg some hir)) (wp_ite (fun q2 => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ⟨?_, ?_⟩⟩) fun _ => wp_throw (G.hE _ _))
    · rw [← f2]; exact Classical.byContradiction fun e => q1 ((bitK 2 (by decide) (by decide)).2 (Bool.eq_false_iff.2 e))
    · cases ir with
      | false => rfl
      | true => exact absurd (show (1 : W) = 0 from q2) (by decide)
  rintro _ s3 ⟨⟨rfl, rfl⟩, k3⟩
  refine show wp (PM.pure (SR.retv 0)) _ _ _ from wp_pure (X := X) ⟨?_, rfl, rfl⟩
  have ek : ((B.shc ns cv).withSort s0).k = B.tys.length := by show (List.map _ (List.range _)).length = _; simp
  have ec := BlE.mbr_ctors B ns hi t
  have c1 : (f.isK && !(i == 0 && ((B.shc ns cv).withSort s0).k == 1 && ((B.shc ns cv).withSort s0).isProp && (match (B.mbr ns i t).ctors with | [c] => c.2 == 0 | _ => false))) = false := by
    cases e : f.isK with
    | false => rfl
    | true =>
      obtain ⟨a0, a1, a2, j, j1, j2⟩ := k1 e
      rw [ek, a1, ec, j1, a0, show ((B.shc ns cv).withSort s0).isProp = true from a2]
      show (true && !(true && (B.ctv j).2 == 0)) = false
      rw [j2]; rfl
  have c2 : (f.hasProjections && !((B.mbr ns i t).ctors.length == 1 && (B.mbr ns i t).nIdx == 0 && !f.isImpredicative)) = false := by
    cases e : f.hasProjections with
    | false => rfl
    | true =>
      obtain ⟨a0, a1, a2⟩ := k2 e
      rw [ec, List.length_map, hL, a0, a2, show (B.mbr ns i t).nIdx = 0 from a1]; rfl
  have c3 : (f.hasEta && !(f.hasProjections && !ir)) = false := by
    cases e : f.hasEta with
    | false => rfl
    | true => obtain ⟨a0, a1⟩ := k3 e; rw [a0, a1]; rfl
  unfold memberFlagsCheck
  have nt : ∀ {b : Bool}, b = false → ¬ b = true := fun e k => by rw [e] at k; exact Bool.noConfusion k
  exact (ite_eq_right (nt c1)).trans ((ite_eq_right (nt c2)).trans ((ite_eq_right (nt c3)).trans rfl))

set_option maxRecDepth 20000 in
/-- **`ind_large_ok`**: the answer other than 0 allows a large eliminator. -/
theorem Kx.Phb.largeOk {x : Kx V G g0 s} (h : x.Phb pl B ns) (hso : x.Lv (s.mem 292057776224) s0) {w : W} {f : IndFlags} (hw : FlW w f) (cv : List Expr) :
    wp (Nm.l_ind_large_ok C w) (x.Rd fun r => r ≠ 0 → (!f.isImpredicative && (((B.shc ns cv).withSort s0).resSort.isNeverZero || (((B.shc ns cv).withSort s0).k == 1 && (((B.shc ns cv).withSort s0).numCtors == 0 || (((B.shc ns cv).withSort s0).numCtors == 1 && (f.hasEta || f.isK)))))) = true) X s := by
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hnt := h.tab.ntl
  have hncl := h.tab.ncl
  have hgp : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  have ek : ((B.shc ns cv).withSort s0).k = B.tys.length := by show (List.map _ (List.range _)).length = _; simp
  have en := numCt B ns cv s0
  have es : ((B.shc ns cv).withSort s0).resSort = s0 := rfl
  obtain ⟨⟨f0, f1⟩, ⟨f2, f3⟩, f4⟩ := hw
  rw [ek, en, es]
  dsimp only [Nm.l_ind_large_ok, Nm.s_ind_large_ok]
  refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨fun q => absurd rfl q, rfl, rfl⟩
  have e0 : f.isImpredicative = false := by rw [← f0]; exact (bitK 0 (by decide) (by decide)).1 q
  rw [e0]
  refine wp_ev (a := s.mem 292057776224) (dm _ _ (by decide)) (wp_retS ?_)
  obtain ⟨l, l1, l2, l3⟩ := hso
  rw [l1]
  refine wp_call ((lv_never_zero_wp G.hctx _ s.dec _ l x.Q.inv.pre.rep.1.lv l2 (Nat.lt_succ_self _)).imp (fun r s1 ⟨m1, m2, m3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have m1 : s1.mem = s.mem := m1
  have no : ∀ {P : Prop}, ((0 : W) ≠ 0 → P) := fun q => absurd rfl q
  refine wp_ite (fun hw => ?_) fun hw => wp_pure ⟨fun _ => ?_, m1, m2⟩
  rotate_left
  · rw [l3] at m3
    cases e : s0.isNeverZero with
    | true => rfl
    | false => exact absurd (m3.2 e) hw
  refine wp_ev (a := nw B.tys.length) ((dm _ _ (by decide)).trans (by rw [m1, h.tab.nt])) (wp_ite (fun _ => wp_pure ⟨no, m1, m2⟩) fun q1 => ?_)
  have a1 : B.tys.length = 1 := nwInj (b := 1) (by omega) (by decide) (Classical.not_not.1 q1)
  refine wp_ev (a := nw (gpo B.gm B.cts.length B.tys.length)) ((dm _ _ (by decide)).trans (by rw [m1, h.na])) (wp_ite (fun q2 => wp_pure ⟨fun _ => ?_, m1, m2⟩) fun _ => wp_popS (wp_seqS ?_))
  · have := (nwZ (by omega)).1 q2
    rw [this, a1]; simp
  have fin : ∀ (vs : List W), wp (PM.pure (SR.retv (0 : W))) (retQ fun r s' => (r ≠ 0 → (!false && (s0.isNeverZero || (B.tys.length == 1 && (gpo B.gm B.cts.length B.tys.length == 0 || (gpo B.gm B.cts.length B.tys.length == 1 && (f.hasEta || f.isK)))))) = true) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s1 :=
    fun _ => wp_pure ⟨no, m1, m2⟩
  refine wp_ite (fun q3 => wp_ite (fun _ => wp_pure (fin [])) fun q4 => wp_pure ⟨fun _ => ?_, m1, m2⟩) fun _ => wp_pure (fin [])
  have a3 : gpo B.gm B.cts.length B.tys.length = 1 := nwInj (b := 1) (by omega) (by decide) q3
  have a4 : f.hasEta = true ∨ f.isK = true := by
    refine Classical.byContradiction fun e => q4 ?_
    rw [show (10 : W) = 2 ||| 8 by decide, BitVec.and_or_distrib_left]
    rw [(bitK (w := w) (m := 2) 1 (by decide) (by decide)).2 (by rw [f1]; exact Bool.eq_false_iff.2 fun h => e (.inr h)), (bitK (w := w) (m := 8) 3 (by decide) (by decide)).2 (by rw [f3]; exact Bool.eq_false_iff.2 fun h => e (.inl h))]
    rfl
  rw [a3, a1]
  rcases a4 with a4 | a4 <;> rw [a4] <;> simp

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.memFlags
#print axioms ConPanqueque.Lift.Front.Kx.Phb.largeOk
