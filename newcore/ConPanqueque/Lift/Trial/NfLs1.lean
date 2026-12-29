import ConPanqueque.Lift.Trial.NfEq

/-!
# Trial: `lvs_eq` answers 0 or 1
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat addK align8_toNat ne_of_toNat lo32_small ld32_congr relName pair pair_toNat)
open ConPanqueque.Lift.Stores (wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (Atoms)
open ConLeche (Level Name)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

set_option maxHeartbeats 2000000 in
/-- **`lvs_eq`** answers 0 or 1. -/
theorem lvs_eq_wp1 (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s)
    {a : Atoms} {s : St σ} {x y : Nat} (hv : LvRep C s.mem a) (hl : LsRep C s.mem a) (hR : LeqRep C s.mem a) (hx : x < a.nls) (hy : y < a.nls)
    (hd : DropOk s.ffi relName) : wp (Nm.l_lvs_eq C (nw x) (nw y)) (fun r s' => LeqSt C a s.mem s.ffi s' ∧
      r = if Level.isEquivList (a.lvls x) (a.lvls y) = true then 1 else 0) X s := by
  obtain ⟨r, P, hP, h26, hL, -⟩ := hl
  have hcap := hv.cap
  have st0 : LeqSt C a s.mem s.ffi s := ⟨SameF.refl _, hR, fun _ _ => rfl⟩
  show wp (Nm.s_lvs_eq C (nw x) (nw y)).1 _ _ _
  dsimp only [Nm.s_lvs_eq]
  refine wp_ite (fun c => wp_pure ⟨st0, ?_⟩) fun c => ?_
  · rw [(nw_eq (by omega) (by omega)).mp c, isEquivList_refl]
    rfl
  have rx := hL.rows x hx; have ry := hL.rows y hy
  have dx := hL.den x hx; have dy := hL.den y hy
  have ox := hL.room x hx; have oy := hL.room y hy
  generalize r x = kx at *
  generalize r y = ky at *
  have lx : kx.l.length < 2 ^ 32 := by omega
  have ly : ky.l.length < 2 ^ 32 := by omega
  refine wp_ev (a := nw kx.l.length) (by exact rx.w4) (wp_ev (a := nw ky.l.length) (by exact ry.w4) ?_)
  refine wp_ite (fun c => wp_pure ⟨st0, ?_⟩) fun c => ?_
  · rw [isEquivList_len (by rw [LsDen.len dx, LsDen.len dy]; exact fun e => c (by rw [e]))]
    rfl
  have hlen : kx.l.length = ky.l.length := (nw_eq lx ly).mp (Decidable.not_not.mp c)
  refine wp_ev (a := bitN kx.nm) (by exact (rx.bytes (by omega)).2) (wp_ite (fun c1 => ?_) fun _ => wp_throw (hX1 _))
  refine wp_ev (a := bitN ky.nm) (by exact (ry.bytes (by omega)).2) (wp_ite (fun c2 => ?_) fun _ => wp_throw (hX1 _))
  have nx : kx.nm = false := by cases h : kx.nm with | false => rfl | true => rw [h] at c1; exact absurd c1 (by decide)
  have ny : ky.nm = false := by cases h : ky.nm with | false => rfl | true => rw [h] at c2; exact absurd c2 (by decide)
  obtain ⟨bx, vx⟩ : (∀ z ∈ kx.l, z < a.nl) ∧ a.lvls x = kx.l.map a.lvl := by
    rcases dx with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · rw [nx] at h1; exact nomatch h1
  obtain ⟨bY, vy⟩ : (∀ z ∈ ky.l, z < a.nl) ∧ a.lvls y = ky.l.map a.lvl := by
    rcases dy with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · rw [ny] at h1; exact nomatch h1
  have rowS : ∀ {s2 : St σ} {j : Nat} {k : LsK}, LsRow C s.mem a j k → j < 2 ^ 26 → k.off + k.l.length ≤ P → LeqSt C a s.mem s.ffi s2 → LsRow C s2.mem a j k :=
    fun {s2 j k} h h1 h2 h3 => h.frame h1 h2 (by omega) rfl fun b b1 b2 => ld32_congr b1 (h3.out _ (lsOwn_leq (.inr (.inl (by rw [align8_toNat]; omega)))))
  rw [vx, vy]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ i, i ≤ kx.l.length ∧ vs = [nw i, nw kx.l.length, nw x, nw y] ∧ LeqSt C a s.mem s.ffi s2 ∧
    Level.isEquivList ((kx.l.drop i).map a.lvl) ((ky.l.drop i).map a.lvl) = Level.isEquivList (kx.l.map a.lvl) (ky.l.map a.lvl)) ?_ ⟨0, Nat.zero_le _, rfl, st0, rfl⟩))
  rintro vs s2 ⟨i, hi, rfl, st, he⟩
  have ci : nw i < nw kx.l.length ↔ i < kx.l.length := nw_lt (by omega) lx
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · have hi' : ¬ i < kx.l.length := fun hi' => by
      have : (if nw i < nw kx.l.length then (1 : W) else 0) = 0 := e
      rw [ite_eq_left (ci.mpr hi')] at this; exact absurd this (by decide)
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at he
    refine wp_pure ⟨st, ?_⟩
    rw [← he]
    rfl
  · have hi' : i < kx.l.length := Decidable.byContradiction fun hi' => e (by
      show (if nw i < nw kx.l.length then (1 : W) else 0) = 0
      rw [ite_eq_right fun q => hi' (ci.mp q)])
    have hi2 : i < ky.l.length := by omega
    have rx2 := rowS rx (by omega) ox st
    have ry2 := rowS ry (by omega) oy st
    rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hi2, List.map_cons, List.map_cons, Level.isEquivList] at he
    have adr : ∀ {o : Nat}, o + i < 2 ^ 32 → (92341796864 : W) + (nw o + nw i) <<< (2 : Nat) = LEA (o + i) := fun {o} h => by
      have : nw o + nw i = nw (o + i) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [nw, BitVec.toNat_ofNat]; omega
      rw [this]; rfl
    refine wp_ev (a := nw kx.off) (by exact rx2.w0) (wp_ev (a := nw kx.l[i]) ?_ (wp_ev (a := nw ky.off) (by exact ry2.w0) (wp_ev (a := nw ky.l[i]) ?_ ?_)))
    · show ld32 C s2.mem (92341796864 + (nw kx.off + nw i) <<< (2 : Nat)) = _
      rw [adr (by omega)]; exact (rx2.el i _ (List.getElem?_eq_getElem hi')).1
    · show ld32 C s2.mem (92341796864 + (nw ky.off + nw i) <<< (2 : Nat)) = _
      rw [adr (by omega)]; exact (ry2.el i _ (List.getElem?_eq_getElem hi2)).1
    refine wp_callC (N := s2.dec.clock) (Nat.le_refl _) (fun _ => by
      show wp (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [nw kx.l[i], nw ky.l[i]]) _ _ _
      rw [Fd_lv_eq hctx]
      exact lv_eq_wp (s := s2.dec.dec) hctx hD hX (hv.frame hD fun q hq => st.out q (lvOwn_leq hq)) st.rep (bx _ (List.getElem_mem hi')) (bY _ (List.getElem_mem hi2))
        (hd.same st.ffi)) ?_
    rintro w s3 - ⟨h3, rfl⟩
    have st3 : LeqSt C a s.mem s.ffi s3 := st.trans h3
    cases hq : Level.isEquiv (a.lvl kx.l[i]) (a.lvl ky.l[i]) with
    | false =>
      refine wp_ite (fun _ => wp_pure ⟨st3, ?_⟩) fun c => absurd rfl c
      rw [← he, hq]; rfl
    | true =>
      refine wp_ite (fun c => absurd (show (1 : W) = 0 from c) (by decide)) fun _ => wp_pure ⟨i + 1, hi', ?_, st3, ?_⟩
      · show [nw i + 1, _, _, _] = _
        rw [nw_succ]
      · rw [← he, hq, Bool.true_and]
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.lvs_eq_wp1
