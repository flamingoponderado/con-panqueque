import ConPanqueque.Lift.Trial.BkMr

/-!
# Trial: the links of a pinned block

**`Kx.links`**: `pk_links` answers with 1 only if the block links its constants as the pinned block does (`blockLinksOk`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN QP2)
open NM.Blk
open ConPanqueque.Lift.Txt (wp_for)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem kdI_copy {ci pin : ConstantInfo} (h : pinCopyOk ci pin = true) : ci.toConstantVal.levelParams.length = pin.toConstantVal.levelParams.length := by
  unfold pinCopyOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- The link check of one place. -/
def linkAt (cs ds : List ConstantInfo) (former : List Name) (c p : ConstantInfo) : Bool :=
  match c, p with
  | .ctorInfo cv _ _ _, _ => cv.levelParams == former
  | .recInfo cv .., .recInfo cvp _ _ _ rules =>
    rules.all fun rl =>
      match constNamed? cs rl.ctor, constNamed? ds rl.ctor with
      | some C, some Cp => pinLinkOk cv.levelParams cvp.levelParams C.toConstantVal.levelParams Cp.toConstantVal.levelParams
      | _, _ => false
  | _, _ => true

theorem blockLinks_of {cs ds : List ConstantInfo} {former : List Name} (hf : ∀ h : 0 < cs.length, former = cs[0].toConstantVal.levelParams) (h : ∀ i (h1 : i < cs.length) (h2 : i < ds.length), linkAt cs ds former cs[i] ds[i] = true) : blockLinksOk cs ds = true := by
  unfold blockLinksOk
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [List.length_zip] at hi
  have h1 : i < cs.length := by omega
  have e := h i h1 (by omega)
  rw [List.getElem_zip]
  have ef : ((cs.head?.map (·.toConstantVal.levelParams)).getD []) = former := by
    rw [hf (by omega)]
    cases cs with
    | nil => exact absurd h1 (Nat.not_lt_zero _)
    | cons a l => rfl
  dsimp only
  rw [ef]
  exact e

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Fd_pk_links (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [112, 107, 95, 108, 105, 110, 107, 115]) [a, b] = Nm.l_pk_links C a b := by unfold Fd; rw [Nm.F_pk_links hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`pk_links`.** -/
theorem Kx.links (x : Kx V G g0 s) {b1 b2 : Nat} (B1 : PbB b1) (B2 : PbB b2) {cs ds : List ConstantInfo} (h1 : x.PbK b1 cs) (h2 : x.PbK b2 ds) (he : cs.length = ds.length) (hp : ∀ i (h : i < cs.length) (h' : i < ds.length), pinCopyOk cs[i] ds[i] = true)
    (h48 : ∀ i (h : i < ds.length), ds[i].toConstantVal.levelParams.length ≤ 48) :
    wp (Fd C Nm.prog (nm [112, 107, 95, 108, 105, 110, 107, 115]) [nw b1, nw b2]) (x.Ret NoW fun r _ _ => r ≠ 0 → blockLinksOk cs ds = true) X s := by
  have n1 := h1.nle; have n2 := h2.nle
  have o1 := B1.lo; have o2 := B1.hi; have o3 := B1.b8; have p1 := B2.lo; have p2 := B2.hi; have p3 := B2.b8
  have la : ∀ {m : W → W} {a o : Nat} {v : Option W}, ld32 C m (nw (a + o)) = v → ld32 C m (nw a + nw o) = v := fun h => by rw [Stores.nw_add]; exact h
  have hg0 : ld64 C s.mem (nw b1) = some (nw cs.length) := (glb G.hA _ _ (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega) (by rw [nw64' (by omega)]; omega)).trans (congrArg some h1.n)
  have ea : ∀ (b i : Nat), nw b + 64 + nw i <<< (6 : Nat) = nw (b + 64 + 64 * i) := fun b i => by
    rw [nw_shl, show nw b + 64 = nw (b + 64) from Stores.nw_add _ _, Stores.nw_add]; congr 1; omega
  rw [Fd_pk_links G.hctx]
  dsimp only [Nm.l_pk_links, Nm.s_pk_links]
  refine wp_ev hg0 (wp_retS (wp_seqI (fun vs s1 => ∃ (fw : W) (former : List Name), vs = [fw, 0, nw cs.length, nw b1, nw b2] ∧ s1 = s ∧ (∀ h : 0 < cs.length, former = cs[0].toConstantVal.levelParams) ∧ (0 < cs.length → x.Nms fw former)) (wp_ite (fun e => ?_) fun e => ?_) ?_))
  · have e0 : cs.length = 0 := nw_inj32 (by omega) (by decide) e
    exact wp_pure ⟨0, [], rfl, rfl, fun h => by omega, fun h => by omega⟩
  · have e0 : 0 < cs.length := Nat.pos_of_ne_zero fun q => e (by rw [q]; rfl)
    obtain ⟨q, -, q1, q2⟩ := ((h1.row 0 e0).cv).1.lps
    refine wp_ev (a := nw q) ?_ (wp_pure ⟨nw q, _, rfl, rfl, fun _ => rfl, fun _ => ⟨q, rfl, q1⟩⟩)
    exact (congrArg (fun z => ld32 C s.mem (z + 8)) (ea b1 0)).trans (la (a := b1 + 64 + 64 * 0) (o := 8) q2)
  rintro _ s1 ⟨fw, former, rfl, rfl, hf, hfw⟩
  refine wp_seqS (wp_for (fun i vs s2 => vs = [fw, nw i, nw cs.length, nw b1, nw b2] ∧ ∃ y : Kx V G g0 s2, x.Le x.top NoW y ∧ ∀ j (h : j < cs.length) (h' : j < ds.length), j < i → linkAt cs ds former cs[j] ds[j] = true) cs.length (by omega) ?_ ?_ ?_ ⟨rfl, x, .refl _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
  · rintro i vs s2 ⟨rfl, -⟩; rfl
  · rintro i vs s2 hi ⟨rfl, y, xy, hN⟩
    have hi' : i < ds.length := by omega
    have hy1 := xy.pbk h1 B1; have hy2 := xy.pbk h2 B2
    have r1 := hy1.row i hi; have r2 := hy2.row i hi'
    have E := kdI_copy (hp i hi hi')
    have L48 := h48 i hi'
    generalize hA1 : b1 + 64 + 64 * i = A1 at *
    generalize hA2 : b2 + 64 + 64 * i = A2 at *
    obtain ⟨c1, k7⟩ := r1.cv; obtain ⟨c2, k7'⟩ := r2.cv
    obtain ⟨q1, -, q11, q12⟩ := c1.lps
    refine wp_ev (a := nw (kdI cs[i])) ((congrArg (ld32 C s2.mem) (ea b1 i)).trans (by rw [hA1]; exact c1.kind)) (wp_popS ?_)
    have w1 : [fw, nw i, nw cs.length, nw b1, nw b2].getD 3 0 + 64 + [fw, nw i, nw cs.length, nw b1, nw b2].getD 1 0 <<< (6 : Nat) = nw A1 := (ea b1 i).trans (congrArg nw hA1)
    have w2 : [fw, nw i, nw cs.length, nw b1, nw b2].getD 4 0 + 64 + [fw, nw i, nw cs.length, nw b1, nw b2].getD 1 0 <<< (6 : Nat) = nw A2 := (ea b2 i).trans (congrArg nw hA2)
    rw [w1, w2]
    -- a constructor's level parameters
    refine wp_seqI (fun vs s3 => vs = [nw (kdI cs[i]), nw A2, nw A1, fw, nw i, nw cs.length, nw b1, nw b2] ∧ s3 = s2.dec ∧ (kdI cs[i] = 5 → cs[i].toConstantVal.levelParams = former)) (wp_ite (fun e => ?_) fun e => ?_) ?_
    · refine wp_ev (a := nw q1) (la (a := A1) (o := 8) q12) (wp_ite (fun _ => ?_) fun e2 => ?_)
      · exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨y.dec, xy.trans y.le_dec xy.top, fun q => absurd rfl q⟩
      · refine wp_pure (X := X) ⟨rfl, rfl, fun _ => ?_⟩
        have e3 : nw q1 = fw := Classical.byContradiction e2
        exact Kx.Nms.uniq (x := y) ⟨q1, rfl, q11⟩ (e3 ▸ xy.nms (hfw (by omega)))
    · exact wp_pure (X := X) ⟨rfl, rfl, fun q => absurd (by rw [q]; rfl) e⟩
    rintro _ s3 ⟨rfl, rfl, hct⟩
    -- a recursor's rules
    refine wp_seqI (fun vs s3 => vs = [nw (kdI cs[i]), nw A2, nw A1, fw, nw i, nw cs.length, nw b1, nw b2] ∧ ∃ z : Kx V G g0 s3, x.Le x.top NoW z ∧ linkAt cs ds former cs[i] ds[i] = true) ?_ ?_
    rotate_left
    · rintro _ s4 ⟨rfl, z, xz, hz⟩
      refine show wp (PM.pure (SR.norm _)) _ X _ from wp_pure (X := X) ⟨by show [_, nw i + 1, _, _, _] = _; rw [nwPl1], z, xz, fun j h h' hj => ?_⟩
      by_cases c0 : j = i
      · subst c0; exact hz
      · exact hN j h h' (by omega)
    have xy' : x.Le x.top NoW y.dec := xy.trans y.le_dec xy.top
    refine wp_ite (fun e => ?_) fun e => ?_
    rotate_left
    · refine wp_pure (X := X) ⟨rfl, y.dec, xy', ?_⟩
      revert hct e r1
      generalize cs[i] = ci
      intro r1 hct e
      cases ci with
      | axiomInfo => exact r1.elim
      | defnInfo => exact r1.elim
      | thmInfo => exact r1.elim
      | indInfo => rfl
      | ctorInfo cv a b T => exact beq_iff_eq.2 (hct rfl)
      | recInfo cv a b k rs => exact absurd rfl e
    have k6 : kdI cs[i] = 6 := nw_inj32 (by omega) (by decide) e
    refine wp_ev (a := nw (kdI ds[i])) c2.kind (wp_ite (fun e' => ?_) fun e' => ?_)
    rotate_left
    · refine wp_pure (X := X) ⟨rfl, y.dec, xy', ?_⟩
      revert k6 e'
      generalize cs[i] = ci; generalize ds[i] = pin
      intro k6 e'
      cases ci <;> cases pin <;> first | rfl | (exact absurd rfl e') | (exact absurd k6 (by dsimp only [kdI]; omega))
    have k6' : kdI ds[i] = 6 := nw_inj32 (by omega) (by decide) e'
    obtain ⟨-, -, -, L1, -⟩ := y.nmsRow (w := nw q1) ⟨q1, rfl, q11⟩
    refine wp_ev (a := nw cs[i].toConstantVal.levelParams.length) (la (a := A1) (o := 12) c1.nlps) (wp_ite (fun _ => ?_) fun e4 => ?_)
    · exact show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ⟨y.dec, xy', fun q => absurd rfl q⟩
    have eA8 : (nw A1 + 8).toNat = A1 + 8 := by rw [show nw A1 + 8 = nw (A1 + 8) from Stores.nw_add _ _, nw64' (by omega)]
    refine wp_popS (wp_seqI (fun vs s1 => vs = [nw cs[i].toConstantVal.levelParams.length, nw cs[i].toConstantVal.levelParams.length, nw (kdI cs[i]), nw A2, nw A1, fw, nw i, nw cs.length, nw b1, nw b2] ∧ ∃ z : Kx V G g0 s1, (∀ k, y.dec.Le k NoW z) ∧ z.top = y.top ∧ z.Tmp cs[i].toConstantVal.levelParams cs[i].toConstantVal.levelParams.length)
      ((y.dec.tmpLoop (k := 2) (r := [nw (kdI cs[i]), nw A2, nw A1, fw, nw i, nw cs.length, nw b1, nw b2]) (a := nw A1) rfl (by omega) (by omega) (by omega) (la (a := A1) (o := 8) q12) ⟨q1, rfl, q11⟩ (by omega)).imp (fun _ s1 ⟨e, z, z1, z2, _, z3⟩ => by subst e; exact ⟨rfl, z, z1, z2, z3⟩) fun _ _ _ q => q) ?_)
    rintro _ s3 ⟨rfl, z, z1, z2, z3⟩
    have xz : x.Le x.top NoW z := xy'.trans (z1 _) (Nat.le_refl _)
    refine z.call (z.dec.tmpParams z3 (by omega)) fun us s4 u u1 u2 => ?_
    have xu : x.Le x.top NoW u := xz.trans u1 xz.top
    obtain ⟨d2, -⟩ := ((xu.pbk h2 B2).row i hi').cv
    rw [hA2] at d2
    obtain ⟨q2, -, q21, q22⟩ := d2.lps
    refine wp_ev (a := nw q2) (la (a := A2) (o := 8) q22) (wp_popS ?_)
    refine u.call (u.dec.instMk ⟨q2, rfl, q21⟩ u2.lz) fun w s5 v v1 ⟨i0, e0, i27, hI, h0⟩ => ?_
    subst e0
    have xv : x.Le x.top NoW v := xu.trans v1 xu.top
    have R2 := (xv.pbk h2 B2).row i hi'
    rw [hA2] at R2
    clear r1 r2 c1 c2 d2 q12 q22 z3 u2
    revert E R2 k6 k6' hI h0
    generalize cs[i] = ci; generalize ds[i] = pin
    intro E k6 k6' hI h0 R2
    obtain ⟨cv, a, b, k, rs, rfl⟩ : ∃ cv a b k rs, ci = .recInfo cv a b k rs := by
      cases ci <;> first | (exact ⟨_, _, _, _, _, rfl⟩) | (exact absurd k6 (by dsimp only [kdI]; omega))
    obtain ⟨cv', a', b', k', rs', rfl⟩ : ∃ cv a b k rs, pin = .recInfo cv a b k rs := by
      cases pin <;> first | (exact ⟨_, _, _, _, _, rfl⟩) | (exact absurd k6' (by dsimp only [kdI]; omega))
    obtain ⟨-, -, -, -, -, -, a6', o', a7', a8', a9'⟩ := R2
    refine wp_ev (la (a := A2) (o := 40) a7') (wp_ev (la (a := A2) (o := 40) a7') (wp_ev (la (a := A2) (o := 36) a6') (wp_popS ?_)))
    have w3 : [nw cv.levelParams.length, nw cv.levelParams.length, nw 6, nw A2, nw A1, fw, nw i, nw cs.length, nw b1, nw b2].getD 9 0 + 67108864 + (nw o' <<< (3 : Nat) + nw o' <<< (2 : Nat)) = nw (b2 + 67108864 + 12 * o') := ruAd b2 o'
    erw [w3]
    refine ((v.linkRules (o := o') (rs := rs') (R := cv.levelParams) (Rp := cv'.levelParams) (i0 := i0) (us := us) (z5 := nw cv.levelParams.length) (z6 := nw 6) (z7 := nw A2) (z8 := nw A1) (z9 := fw) (z10 := nw i) (z11 := nw cs.length) B1 B2 (xv.pbk h1 B1) (xv.pbk h2 B2) a8' (fun j h => a9' j h) E hI i27 fun h => ?_).imp ?_ fun _ _ _ q => q)
    · subst h; exact hI.2.symm.trans h0
    · rintro _ s6 ⟨z, z1, rfl | ⟨⟨b'', j'', rfl⟩, hL⟩⟩
      · exact ⟨z, xv.trans z1 xv.top, fun q => absurd rfl q⟩
      · refine ⟨rfl, z, xv.trans z1 xv.top, ?_⟩
        exact List.all_eq_true.2 fun rl h => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h; exact hL j hj hj
  · rintro vs s2 ⟨rfl, y, xy, hN⟩
    exact show wp (PM.pure (SR.retv 1)) _ X _ from wp_pure (X := X) ⟨y, xy, fun _ => blockLinks_of hf fun j h h' => hN j h h' h⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.links
