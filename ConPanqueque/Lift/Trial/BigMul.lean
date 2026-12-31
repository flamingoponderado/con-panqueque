import ConPanqueque.Lift.Trial.BigSqr

/-!
# Trial: products

`bg_mul_raw` and `bg_mul`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The limbs at a place are what they are. -/
theorem Src.uniq {m : W → W} {p : W} {l l' : List Nat} (h : Src C m p l) (h' : Src C m p l') (e : l.length = l'.length) : l = l' := by
  apply List.ext_getElem? 
  intro j
  by_cases hj : j < l.length
  · obtain ⟨x, hx⟩ := get_of hj
    obtain ⟨y, hy⟩ := get_of (l := l') (j := j) (by omega)
    rw [hx, hy, nw_inj (h.lim.get hx) (h'.lim.get hy) (Option.some.inj ((h.rd hx).symm.trans (h'.rd hy)))]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem Fd_bg_mul_raw (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 109, 117, 108, 95, 114, 97, 119]) [a, b, c, d, e] = Nm.l_bg_mul_raw C a b c d e := by
  unfold Fd; rw [Nm.F_bg_mul_raw h]; rfl

set_option maxRecDepth 4000 in
/-- **`bg_mul_raw`**: the product; scratch slot 7 may be used. -/
theorem bg_mul_raw_wp (hctx : CtxOK C Nm.prog Nm.exns) {s : St σ} {pa pb pr : W} {N : Nat} {a b : List Nat} (hS : Slot C pr N) (h7 : Slot C 139720683520 33555456) (N2 : N % 2 = 0) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b)
    (a0 : 0 < a.length) (b0 : 0 < b.length) (hN : (a.length + b.length + 1) / 2 * 2 ≤ N) (hl : N < 2 ^ 31) (a8 : pa.toNat % 8 = 0) (b8 : pb.toNat % 8 = 0) (aa : Dis pa a.length pr N) (ab : Dis pb b.length pr N)
    (a7 : Dis pa a.length 139720683520 33555456) (r7 : Dis pr N 139720683520 33555456) :
    wp (Nm.l_bg_mul_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ Out2 s.mem s'.mem pr N 139720683520 33555456 ∧ ∃ out n, Src C s'.mem pr out ∧ out.length ≤ N ∧
      w = nw n ∧ n ≤ a.length + b.length ∧ n ≤ out.length ∧ val (out.take n) = val a * val b ∧ (Top a → Top b → Top (out.take n))) X s := by
  show wp (Nm.s_bg_mul_raw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_mul_raw]
  simp only [Fd_bg_sqr hctx]
  refine wp_retS (wp_seqI (fun vs s' => vs = [pa, nw a.length, pb, nw b.length, pr] ∧ s' = s) ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => ?_
    obtain ⟨q1, q2⟩ : pa = pb ∧ nw a.length = nw b.length := by
      by_cases c1 : pa = pb <;> by_cases c2 : nw a.length = nw b.length <;> simp [c1, c2] at q ⊢
    obtain rfl := q1
    have q2 : a.length = b.length := nw_inj (by omega) (by omega) q2
    obtain rfl := ha.uniq hb q2
    have hS2 : Slot C pr (2 * a.length) := hS.mono (by omega)
    have d1 : Dis pa a.length pr (2 * a.length) := by unfold Dis at aa ⊢; omega
    refine wp_popS (wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ Out2 s.mem s'.mem pr N 139720683520 33555456 ∧ ∃ out n, SqR C s'.mem pr a (vs.getD 0 0) out n ∧ (Top a → Top (out.take n))) ?_ ?_)
    · refine wp_ite (fun c => ?_) fun _ => ?_
      · have c : (nw a.length).toNat < (4194304 : W).toNat := c
        rw [nwT (by omega), show (4194304 : W).toNat = 4194304 from rfl] at c
        refine wp_call ((bg_sqr_wp hctx a.length (s := s.dec) rfl a8 hS2 (h7.mono (by omega)) ha a0 (by omega) d1 (by unfold Dis at a7 ⊢; omega) (by unfold Dis at r7 ⊢; omega)).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s1 ⟨e1, o1, out, n, hR, ht⟩
        exact wp_pure ⟨e1, fun q q1 q2 => o1 q (fun z => q1 ⟨z.1, by have := z.2; omega⟩) (fun z => q2 ⟨z.1, by have := z.2; omega⟩), out, n, hR, fun _ => ht⟩
      · refine wp_call ((bg_sqr_raw_wp (s := s.dec) hS2 ha a0 (by omega) d1).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s1 ⟨e1, out, n, hA, hR, ht⟩
        exact wp_pure ⟨e1, fun q q1 _ => hA.same q (by unfold InR at q1; omega), out, n, hR, ht⟩
    · rintro vs s1 ⟨e1, o1, out, n, hR, ht⟩
      have h1 := hR.len; have h2 := hR.n_
      exact wp_pure ⟨e1, o1, out, n, hR.src, by omega, hR.w_, by omega, h2, hR.vt, fun t _ => ht t⟩
  rintro vs s' ⟨rfl, hs⟩
  obtain rfl : s = s' := hs.symm
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have en : nw a.length + nw b.length = nw (a.length + b.length) := (BitVec.ofNat_add _ _).symm
  obtain ⟨n, hn⟩ : ∃ n, a.length + b.length = n + 1 := ⟨a.length + b.length - 1, by omega⟩
  rw [en]
  refine wp_popS (wp_seqI (Q := popQ _ (retQ _)) (fun vs s' => vs = [nw (a.length + b.length), pa, nw a.length, pb, nw b.length, pr] ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr N (List.replicate ((a.length + b.length + 1) / 2 * 2) 0)) ?_ ?_)
  · refine wp_call ((bg_zero_wp (s := s.dec) hS hN (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
    exact fun _ s1 ⟨e1, e2⟩ => wp_pure ⟨rfl, e1, e2⟩
  rintro vs s1 ⟨rfl, e1, hA1⟩
  have hvl : val a * val b < 2 ^ (32 * (a.length + b.length)) := by
    rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' (val_lt ha.lim) (val_lt hb.lim)
  refine wp_seqI (fun vs s' => vs = [nw (a.length + b.length), pa, nw a.length, pb, nw b.length, pr] ∧ s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr N out ∧ out.length = (a.length + b.length + 1) / 2 * 2 ∧
    val out = val a * val b) ?_ ?_
  · refine wp_call ((bg_mac_wp (s := s1.dec) hS N2 hA1 (by rw [List.length_replicate]; exact hN) hl ha hb aa ab a8 b8 (by rw [List.length_replicate]; omega) (by
      rw [val_zeros, Nat.zero_add, List.length_replicate]
      exact Nat.lt_of_lt_of_le hvl (Nat.pow_le_pow_right (by decide) (by omega)))).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨e2, out, h1, h2, h3⟩
    rw [List.length_replicate] at h2
    rw [val_zeros, Nat.zero_add] at h3
    exact wp_pure ⟨rfl, e2.trans e1, out, h1, h2, h3⟩
  rintro vs s2 ⟨rfl, e2, out, hA, hol, hv⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨z, hz⟩ := get_of (l := out) (j := n) (by omega)
  rw [hn, nw_pred', shl_off4]
  have hzl := hA.src.lim.get hz
  have h2 := val_take_succ hz
  -- the room above the product stays zero
  have hvn : val (out.take (n + 1)) = val a * val b := by
    have h3 := val_split out (n + 1) (by omega)
    rw [hv] at h3
    rcases Nat.eq_zero_or_pos (val (out.drop (n + 1))) with c | c
    · rw [c] at h3; omega
    · have : 2 ^ (32 * (n + 1)) * 1 ≤ 2 ^ (32 * (n + 1)) * val (out.drop (n + 1)) := Nat.mul_le_mul_left _ c
      rw [hn] at hvl; omega
  have hf : out.take (n + 1) = out.take n ++ [z] := by rw [List.take_add_one, hz]; rfl
  have oo : Out2 s.mem s2.mem pr N 139720683520 33555456 := fun q q1 _ => hA.same q (by unfold InR at q1; omega)
  refine wp_ev (a := nw z) (by exact hA.rd hz) (wp_seqI (fun vs s' => s' = s2 ∧ ∃ n, vs.getD 0 0 = nw n ∧ n ≤ a.length + b.length ∧ n ≤ out.length ∧
    val (out.take n) = val a * val b ∧ (Top a → Top b → Top (out.take n))) ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨rfl, n, rfl, by omega, by omega, ?_, fun ta tb => ?_⟩) fun q => wp_pure ⟨rfl, n + 1, rfl, by omega, by omega, hvn, fun ta tb => ?_⟩
    · obtain rfl : z = 0 := nw_inj hzl (by decide) q
      rw [← hvn, h2]; simp
    · obtain rfl : z = 0 := nw_inj hzl (by decide) q
      refine Top.of_ge (n := n - 1) (hA.src.lim.take n) (by rw [List.length_take]; omega) ?_
      have g1 := ta.ge a0; have g2 := tb.ge b0
      have g3 := Nat.mul_le_mul g1 g2
      rw [← Nat.pow_add, ← hvn, h2, Nat.mul_zero, Nat.add_zero, ← Nat.mul_add, show a.length - 1 + (b.length - 1) = n - 1 by omega] at g3
      exact g3
    · rw [hf]
      intro e
      rw [List.getLast?_concat] at e
      exact q (by rw [Option.some.inj e]; rfl)
  · rintro vs s3 ⟨rfl, n, g1, g2, g3, g4, g5⟩
    exact wp_pure ⟨e2, oo, out, n, hA.src, by omega, g1, by omega, g3, g4, g5⟩

theorem slot7 (hD : DomS C) : Slot C 139720683520 33555456 := slotS hD (k := 7) (by decide) (by decide)

theorem Pl.dis7 {e n : Nat} {R : Prop} {p : W} (h : Pl e R p n) : Dis p n 139720683520 33555456 := by
  have : (139720683520 : W).toNat = 139720683520 := rfl
  unfold Pl at h; unfold Dis; omega

/-- The place of a result is apart from scratch slot 7. -/
theorem dis7 {d : W} (h7 : d.toNat + 4 * 33555456 ≤ 139720683520 ∨ 139854905344 ≤ d.toNat) : Dis d 33555456 139720683520 33555456 := by
  have : (139720683520 : W).toNat = 139720683520 := rfl
  unfold Dis; omega

theorem ORep.zero {m m' : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} {R : Prop} (h : BigC C m N off L keep) {x : W} {n : Nat} (hx : ORep C m' N L R x n) : x = 0 ↔ n = 0 := by
  have hl := hx.lt h
  constructor
  · intro e
    have : n < 2 ^ 32 := hl.1.mp (by rw [e]; decide)
    exact nw_inj this (by decide) ((hl.2 this).symm.trans e)
  · intro e; rw [hl.2 (by omega), e]; rfl

/-- **`bg_mul`** -/
theorem bg_mul_wp (hctx : CtxOK C Nm.prog Nm.exns) {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hR : Ref X) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep)
    {x y d : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b) (hd : Dst C (off N) R d) (h7 : d.toNat + 4 * 33555456 ≤ 139720683520 ∨ 139854905344 ≤ d.toNat) :
    wp (Nm.l_bg_mul C x y d) (LPost C d (a * b) s) X s := by
  show wp (Nm.s_bg_mul C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_mul]
  simp only [Fd_bg_mul_raw hctx]
  have zero : ∀ {n}, n = 0 → LPost C d n s 0 s := fun e => ⟨rfl, fun _ _ _ _ => rfl, [], 0, (Arr.start hd.slot).src, Nat.le_refl _, by decide, rfl, by decide, e.symm⟩
  refine wp_ite (fun q1 => wp_pure (zero ?_)) fun q1 => wp_ite (fun q2 => wp_pure (zero ?_)) fun q2 => ?_
  · rw [(hx.zero h).mp q1, Nat.zero_mul]
  · rw [(hy.zero h).mp q2, Nat.mul_zero]
  have na : a ≠ 0 := fun e => q1 ((hx.zero h).mpr e)
  have nb : b ≠ 0 := fun e => q2 ((hy.zero h).mpr e)
  refine wp_retS (wp_ldP (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have la0 : 0 < la.length := List.length_pos_iff.mpr fun e => na (by rw [← t.va, e]; rfl)
  have lb0 : 0 < lb.length := List.length_pos_iff.mpr fun e => nb (by rw [← t.vb, e]; rfl)
  refine wp_ev (by exact t.na) (wp_ev (by exact t.nb) (wp_ite (fun _ => wp_throw (hR _)) fun z => ?_))
  have z : ¬ ((33554432 : W) + 1).toNat < (nw la.length + nw lb.length).toNat := z
  rw [show ((33554432 : W) + 1).toNat = 33554433 from rfl, show nw la.length + nw lb.length = nw (la.length + lb.length) from (BitVec.ofNat_add _ _).symm, nwT (by omega)] at z
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.rb) (wp_popS ?_))
  refine wp_call ((bg_mul_raw_wp hctx (s := s1.dec) hd.slot (slot7 hD) (by decide) t.sa t.sb la0 lb0 (by omega) (by decide) t.a8 t.b8 (hd.ap _ _ t.pla).dis (hd.ap _ _ t.plb).dis t.pla.dis7 (dis7 h7)).imp ?_
    fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨e1, o1, out, n, h1, h2, rfl, h3, h4, h5, -⟩
  refine wp_ite (fun _ => wp_throw (hR _)) fun z => wp_pure ⟨e1.trans t.ffi, fun q q1 q2 q3 => (o1 q q3 ?_).trans (t.same q q1), out, n, h1, h4, h2, rfl, ?_, by rw [h5, t.va, t.vb]⟩
  · exact q2
  · have z : ¬ (33554432 : W).toNat < (nw n).toNat := z
    rw [nwT (by omega), show (33554432 : W).toNat = 33554432 from rfl] at z; omega

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_mul_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_mul_wp
