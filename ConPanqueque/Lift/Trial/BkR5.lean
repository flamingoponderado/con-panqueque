import ConPanqueque.Lift.Trial.BkR4

/-!
# Trial: the block is read, fifth part

**`rd_grp`** (the groups of constructors and the lists in the pool), **`rd_elim`** (is there a level for the elimination, and which).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The groups in memory.** -/
structure GpR (C : Ctx) (m : W → W) (B : BlE) (off : Nat) : Prop where
  mb : ColF C m 292066164736 48 B.cts.length fun j => posW (B.gm j)
  of : ColF C m 292058824704 56 B.tys.length fun i => nw (off + gpo B.gm B.cts.length i)
  ln : ColF C m 292058824704 60 B.tys.length fun i => nw (gpu B.gm B.cts.length i).length
  el : PolG C m B.gm B.tys.length B.cts.length off B.cts.length
  al : m 292057776256 = nw off
  na : m 292057776264 = nw (gpo B.gm B.cts.length B.tys.length)
  pl : m 292057776160 = nw (off + gpo B.gm B.cts.length B.tys.length)
  bd : off + B.cts.length ≤ 134217728

/-- The cells of the groups. -/
def GrZ (q : W) : Prop := q = 292057776256 ∨ q = 292057776264 ∨ q = 292057776160

theorem GrZ.ntb {q : W} (h : GrZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with rfl | rfl | rfl <;> (unfold TbA TbC; decide)

/-- The half words of the groups. -/
def GrS (B : BlE) (off : Nat) (b : W) : Prop := Col 292066164736 48 B.cts.length b ∨ GrT B.tys.length b ∨ PolS off (off + B.cts.length) b

theorem GrS.sta {B : BlE} {off : Nat} {b : W} (hnt : B.tys.length ≤ 16384) (hnc : B.cts.length ≤ 65536) (h : GrS B off b) : ¬ StA off b := by
  rcases h with h | (h | h) | ⟨o, o1, o2, o3⟩
  · exact colC_sta hnc h
  · exact colT_sta hnt (.inr (.inl rfl)) h
  · exact colT_sta hnt (.inr (.inr rfl)) h
  · rintro (⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨j, o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩) <;> omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem PolS.not_row {T o : W} {n lo hi : Nat} (hT : T = 292058824704 ∨ T = 292059873280 ∨ T = 292066164736) (hn : n ≤ 65536) (hn2 : T ≠ 292066164736 → n ≤ 16384) (ho : o.toNat < 64) : ∀ i, i < n → ¬ PolS lo hi (T + nw i <<< (6 : Nat) + o) := fun i hi ⟨a, _, _, a3⟩ => by
  have h1 := (row_num (i := i) (o := o) hT (by omega) (fun q => by have := hn2 q; omega) ho).1
  rw [h1] at a3
  have : T.toNat + 64 * i + 64 ≤ 292070359040 := by
    rcases hT with rfl | rfl | rfl
    · have := hn2 (by decide); have e : (292058824704 : W).toNat = 292058824704 := rfl; omega
    · have := hn2 (by decide); have e : (292059873280 : W).toNat = 292059873280 := rfl; omega
    · have e : (292066164736 : W).toNat = 292066164736 := rfl; omega
  omega

theorem gm_one {B : BlE} (h : B.tys.length = 1) : B.gm = fun _ => some 0 := funext fun _ => ite_eq_left h
theorem gm_more {B : BlE} (h : B.tys.length ≠ 1) : B.gm = B.cm := funext fun _ => ite_eq_right h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One member**: every constructor is in its group. -/
theorem gr_one (x : Kx V G g0 s) {B : BlE} (hnc : B.cts.length ≤ 65536) {off : Nat} (hof : off + B.cts.length ≤ 134217728) {p : W} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Lt x.top NoW (fun b => Col 292066164736 48 B.cts.length b ∨ PolS off (off + B.cts.length) b) y → ColF C s'.mem 292066164736 48 B.cts.length (fun _ => 1) → (∀ a, a < B.cts.length → ld32 C s'.mem (plP (off + a)) = some (nw a)) →
      Q (.norm [nw B.cts.length, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 5 0 then 1 else 0)) (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292326211584 + (x.getD 1 0 + x.getD 0 0) <<< (2 : Nat)) (x.getD 0 0))
        (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292066164736 + x.getD 0 0 <<< (6 : Nat) + 48) 1) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))))
      (0 :: [nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])) Q X s := by
  refine wp_count (n := B.cts.length) (by omega) (fun j vs s2 => ∃ z : Kx V G g0 s2, j ≤ B.cts.length ∧ vs = nw j :: [nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt x.top NoW (fun b => Col 292066164736 48 B.cts.length b ∨ PolS off (off + B.cts.length) b) z ∧
    ColF C s2.mem 292066164736 48 j (fun _ => 1) ∧ ∀ a, a < j → ld32 C s2.mem (plP (off + a)) = some (nw a)) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨z, _, h2, h3, h4, h5⟩ => by subst h2; exact hk s2 z h3 h4 h5)
    (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rintro j vs s2 hj ⟨z0, -, rfl, z1, z2, z3⟩
  obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt x.top NoW (fun b => Col 292066164736 48 B.cts.length b ∨ PolS off (off + B.cts.length) b) z ∧ ColF C s2.dec.mem 292066164736 48 j (fun _ => 1) ∧ ∀ a, a < j → ld32 C s2.dec.mem (plP (off + a)) = some (nw a) :=
    ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)).ltN z1.top, z2, z3⟩
  have pq : (plP (off + j)).toNat = 292326211584 + 4 * (off + j) := pl_at (by omega)
  obtain ⟨m1, e1, e2, u, u1, u2⟩ := z.wrow (a := plP (off + j)) (nw j) (by omega) (by unfold TbA; omega)
  refine wp_upd (m := m1) (by rw [← e1]; show ConPanqueque.Lift.st32 C s2.dec.mem (292326211584 + (nw off + nw j) <<< (2 : Nat)) _ = _; rw [nwA]; rfl) ?_
  have hT0 : (292066164736 : W) = 292058824704 ∨ (292066164736 : W) = 292059873280 ∨ (292066164736 : W) = 292066164736 := .inr (.inr rfl)
  obtain ⟨b1, b2, b3⟩ := row_num (T := 292066164736) (i := j) (o := 48) hT0 (by omega) (fun q => absurd rfl q) (by decide)
  have a0 : (292066164736 : W).toNat = 292066164736 := rfl
  have a1 : (48 : W).toNat = 48 := rfl
  obtain ⟨m2, e3, e4, v, v1, v2⟩ := u.wrow (a := rwC j + 48) 1 (b2 (by decide)) b3
  have c1 : ColF C m1 292066164736 48 j (fun _ => 1) := z2.move (u1 0 NoW) hT0 (by omega) (fun q => absurd rfl q) (by decide) fun i hi q =>
    PolS.not_row (T := 292066164736) (o := 48) (lo := off) (hi := off + B.cts.length) (n := j) hT0 (by omega) (fun q => absurd rfl q) (by decide) i hi (by rw [show (292066164736 + nw i <<< (6 : Nat) + 48 : W) = plP (off + j) from q]; exact ⟨off + j, by omega, by omega, pq⟩)
  refine wp_upd e3 (wp_pure ⟨v, hj, by show (nw j + 1) :: _ = _; rw [nw_succ], (z1.trans ((u1 x.top NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact .inr ⟨off + j, by omega, by omega, pq⟩) (Nat.le_refl _)).trans
    ((v1 x.top NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact .inl ⟨j, hj, b1⟩) (Nat.le_refl _), c1.push hT0 hj hnc (fun q => absurd rfl q) (by decide) rfl (v1 0 NoW) (by rw [e4]; rfl), fun a ha => ?_⟩)
  have pa : (plP (off + a)).toNat = 292326211584 + 4 * (off + a) := pl_at (by omega)
  have b1 : (rwC j + 48).toNat = _ := b1
  refine ((v1 0 NoW).hw _ (by omega) (by unfold TbA; omega) fun q => by have := congrArg BitVec.toNat q; omega).trans ?_
  by_cases d : a = j
  · subst d; rw [e2, lo32_of (by rw [nw_toNat (by omega)]; omega)]
  · exact ((u1 0 NoW).hw _ (by omega) (by unfold TbA; omega) fun q => by have := congrArg BitVec.toNat q; omega).trans (z3 a (by omega))

theorem PolG.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z S : W → Prop} {f : Nat → Option Nat} {nt nc off j : Nat} (h : PolG C s.mem f nt nc off j) (hj : j ≤ nc) (ho : off + nc ≤ 134217728) (hl : x.Lt k Z S y) (hS : ∀ b, S b → ¬ PolS off (off + nc) b) :
    PolG C s'.mem f nt nc off j := fun r hr a ha => by
  have h1 := gpu_le (f := f) (m := r) hj
  have h2 := gpo_mono (f := f) (n := nc) (m := r) (m' := r + 1) (Nat.lt_add_one r)
  have h3 := gpo_le (f := f) (n := nc) (m := r + 1)
  have pa : (plP (off + gpo f nc r + a)).toNat = 292326211584 + 4 * (off + gpo f nc r + a) := pl_at (by omega)
  exact (hl.hw _ (by omega) (by unfold TbA; omega) fun q => hS _ q ⟨_, by omega, by omega, pa⟩).trans (h r hr a ha)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The groups.** -/
theorem rd_grp (x : Kx V G g0 s) {off : Nat} {B : BlE} (hT : x.Tab off B) (h0 : 0 < B.tys.length) (hM : x.Mem B.names) (hL : x.Ls (s.mem 292057776184) (B.lps.map .param)) (hP : s.mem 292057776160 = nw off) {p : W} {R : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Lt x.top GrZ (GrS B off) y → GpR C s'.mem B off → wp (R [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) Q X s') :
    wp (PM.ev (fun x => ld64 C x.mem 292057776160) fun v => if 134217728 ≤ v + [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length].getD 3 0 + 1 then PM.throw (nm [69, 114, 114]) 11 else
      PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776256 v) ((if [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length].getD 4 0 = 1 then
        PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 5 0 then 1 else 0)) (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292326211584 + (x.getD 1 0 + x.getD 0 0) <<< (2 : Nat)) (x.getD 0 0))
            (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292066164736 + x.getD 0 0 <<< (6 : Nat) + 48) 1) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))) (0 :: v :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])).seqS fun x =>
          PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + 56) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + 60) (x.getD 5 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776264 (x.getD 5 0))
            (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776160 (x.getD 1 0 + x.getD 5 0)) (PM.pure (SR.norm x))))))
       else PM.popS List.tail ((Nm.l_xalloc C (([p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length].getD 4 0 + 1) <<< (2 : Nat))).call (fun w => PM.popS (fun vs => vs.tail.tail)
        ((PM.while (fun x1 _ => some (if x1.getD 0 0 ≤ x1.getD 7 0 then 1 else 0)) (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))
            (0 :: w :: v :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])).seqS fun x => PM.popS List.tail
          ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 7 0 then 1 else 0)) (fun x => (Nm.l_ind_ctor_member C (x.getD 0 0)).call (fun w =>
              PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292066164736 + x.getD 0 0 <<< (6 : Nat) + 48) w) (PM.popS List.tail
                ((if w = 0 then PM.pure (SR.norm (w :: x)) else PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + (w - 1) <<< (2 : Nat))) fun y =>
                  PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + (w - 1) <<< (2 : Nat)) (y + 1)) (PM.pure (SR.norm (w :: x)))).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))) PM.throw) (0 :: x)).seqS fun x => PM.popS List.tail
            ((PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + x.getD 2 0 <<< (2 : Nat))) fun v =>
                PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + x.getD 2 0 <<< (6 : Nat) + 56) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + x.getD 2 0 <<< (6 : Nat) + 60) v)
                  (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 3 0 + x.getD 2 0 <<< (2 : Nat)) (x.getD 0 0)) (PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + v)).set 2 (x.getD 2 0 + 1))))))) (x.getD 3 0 :: x.set 1 0)).seqS fun x =>
              (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 8 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (292066164736 + x.getD 1 0 <<< (6 : Nat) + 48)) fun v => PM.popS List.tail
                  ((if v = 0 then PM.pure (SR.norm (v :: x)) else PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + (v - 1) <<< (2 : Nat))) fun v_6 =>
                    PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292326211584 + v_6 <<< (2 : Nat)) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 3 0 + (v - 1) <<< (2 : Nat)) (v_6 + 1)) (PM.pure (SR.norm (v :: x))))).seqS
                    fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) (x.set 1 0)).seqS fun x =>
                PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776264 (x.getD 0 0 - x.getD 4 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776160 (x.getD 0 0)) (PM.pure (SR.norm x))))))) PM.throw)).seqS R)) Q X s := by
  have hnt := hT.ntl
  have hnc := hT.ncl
  have hpl := hT.pll
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_
  rw [hP]
  show wp (ite (134217728 ≤ nw off + nw B.cts.length + 1) _ _) _ _ _
  rw [nwA, nw_succ]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_
  have hof : off + B.cts.length ≤ 134217728 := by
    have : ¬ 134217728 ≤ off + B.cts.length + 1 := fun h => hc ((nw_le' (a := 134217728) (by decide) (by omega)).2 h)
    omega
  obtain ⟨e1, y, y1, y2⟩ := x.wcel (a := 292057776256) (nw off) (by decide) (by decide)
  have xy : x.Lt x.top GrZ (GrS B off) y := (y1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide) |>.mono (Nat.le_refl _) (fun q hq => .inl hq) fun _ h => h
  have cal : (upd1 s.mem 292057776256 (nw off)) 292057776256 = nw off := upd1_self s.mem 292057776256 _
  refine wp_upd e1 (wp_seqS (wp_ite (fun h1 => wp_popS ?_) fun h1 => wp_popS ?_))
  · have h1 : B.tys.length = 1 := nw_inj (b := 1) (by omega) (by decide) h1
    refine wp_seqS (gr_one y hnc hof fun s2 z z1 z2 z3 => ?_)
    have hT0 : (292058824704 : W) = 292058824704 ∨ (292058824704 : W) = 292059873280 ∨ (292058824704 : W) = 292066164736 := .inl rfl
    have hTC : (292066164736 : W) = 292058824704 ∨ (292066164736 : W) = 292059873280 ∨ (292066164736 : W) = 292066164736 := .inr (.inr rfl)
    have r56 : (292058824704 + 56 : W) = rwT 0 + 56 := by decide
    have r60 : (292058824704 + 60 : W) = rwT 0 + 60 := by decide
    have n56 : (292058824704 + 56 : W).toNat = 292058824704 + 64 * 0 + 56 := by decide
    have n60 : (292058824704 + 60 : W).toNat = 292058824704 + 64 * 0 + 60 := by decide
    obtain ⟨m1, e2, e3, u, u1, u2⟩ := z.wrow (a := 292058824704 + 56) (nw off) (by decide) (by unfold TbA; decide)
    refine wp_upd e2 ?_
    obtain ⟨m2, e4, e5, v, v1, v2⟩ := u.wrow (a := 292058824704 + 60) (nw B.cts.length) (by decide) (by unfold TbA; decide)
    refine wp_upd e4 ?_
    obtain ⟨e6, t, t1, t2⟩ := v.wcel (a := 292057776264) (nw B.cts.length) (by decide) (by decide)
    refine wp_upd e6 ?_
    obtain ⟨e7, r, r1, r2⟩ := t.wcel (a := 292057776160) (nw off + nw B.cts.length) (by decide) (by decide)
    refine wp_upd e7 (wp_pure ?_)
    have zr0 : z.Lt x.top GrZ (GrT B.tys.length) r := by
      refine (((u1 _ GrZ).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact .inl ⟨0, h0, n56⟩).trans ((v1 _ GrZ).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact .inr ⟨0, h0, n60⟩) (Nat.le_refl _)).trans
        (((t1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inl hq)) fun _ h => h) (Nat.le_refl _) |>.trans
        (((r1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inr hq)) fun _ h => h) (Nat.le_refl _)
    have ur : u.Lt x.top GrZ (fun b => b = 292058824704 + 60) r := ((v1 _ GrZ).trans (((t1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inl hq)) fun _ h => h) (Nat.le_refl _)).trans
        (((r1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inr hq)) fun _ h => h) (Nat.le_refl _)
    have vr : v.Lt x.top GrZ (fun _ => False) r := (((t1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inl hq)) fun _ h => h).trans
        (((r1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inr hq)) fun _ h => h) (Nat.le_refl _)
    have yz : y.Lt x.top GrZ (GrS B off) z := z1.mono (Nat.le_of_eq y2.symm) (fun _ h => h.elim) fun b hb => hb.elim .inl fun h => .inr (.inr h)
    refine hk _ r ((xy.trans yz (Nat.le_refl _)).trans (zr0.mono (Nat.le_refl _) (fun _ h => h) fun _ h => .inr (.inl h)) (Nat.le_refl _)) ?_
    have g0 : gpu (fun _ => some 0) B.cts.length 0 = List.range B.cts.length := gpu_all fun _ _ => rfl
    have g1 : gpo (fun _ => some 0) B.cts.length 1 = B.cts.length := by show 0 + _ = _; rw [g0, List.length_range, Nat.zero_add]
    have z256 : s2.mem 292057776256 = nw off := (z1.cel (by unfold Pst; decide) (by unfold TbA; decide) fun q => q).trans cal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hof⟩ <;> try rw [gm_one h1]
    · exact z2.move zr0 hTC hnc (fun q => absurd rfl q) (by decide) fun i hi q => by
        have a1 := (row_num (T := 292066164736) (i := i) (o := 48) hTC (by omega) (fun q => absurd rfl q) (by decide)).1
        have a0 : (292066164736 : W).toNat = 292066164736 := rfl
        rcases q with ⟨a, a2, a3⟩ | ⟨a, a2, a3⟩ <;> omega
    · intro i hi
      obtain rfl : i = 0 := by omega
      refine (ur.hw _ (by decide) (by unfold TbA; decide) (by decide)).trans ?_
      rw [← r56, e3, lo32_of (by rw [nw_toNat (by omega)]; omega)]; rfl
    · intro i hi
      obtain rfl : i = 0 := by omega
      refine (vr.hw _ (by decide) (by unfold TbA; decide) id).trans ?_
      rw [← r60, e5, lo32_of (by rw [nw_toNat (by omega)]; omega)]
      show _ = some (nw (gpu (fun _ => some 0) B.cts.length 0).length)
      rw [g0, List.length_range]
    · refine PolG.move (x := z) (y := r) (fun i hi a ha => ?_) (Nat.le_refl _) hof zr0 fun b hb ⟨a, a1, a2, a3⟩ => by
        rcases hb with ⟨a, a2, a3⟩ | ⟨a, a2, a3⟩ <;> omega
      obtain rfl : i = 0 := by omega
      have ha' : a < B.cts.length := by rw [g0, List.length_range] at ha; exact ha
      show ld32 C s2.mem (plP (off + 0 + a)) = _
      rw [Nat.add_zero, z3 a ha', List.getElem_of_eq g0 ha, List.getElem_range]
    · show upd1 (upd1 m2 292057776264 (nw B.cts.length)) 292057776160 (nw off + nw B.cts.length) 292057776256 = _
      rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide)]
      exact ((v1 0 NoW).cel (by unfold Pst; decide) (by unfold TbA; decide) id).trans (((u1 0 NoW).cel (by unfold Pst; decide) (by unfold TbA; decide) id).trans z256)
    · rw [h1, g1]
      show upd1 (upd1 m2 292057776264 (nw B.cts.length)) 292057776160 (nw off + nw B.cts.length) 292057776264 = _
      rw [upd1_ne _ _ (by decide), upd1_self]
    · rw [h1, g1]
      show upd1 (upd1 m2 292057776264 (nw B.cts.length)) 292057776160 (nw off + nw B.cts.length) 292057776160 = _
      rw [upd1_self, nwA]
  · have h1 : B.tys.length ≠ 1 := fun q => h1 (by show nw B.tys.length = 1; rw [q]; rfl)
    show wp (PM.call (Nm.l_xalloc C ((nw B.tys.length + 1) <<< (2 : Nat))) _ _) _ _ _
    rw [nw_succ]
    refine wp_call ((y.dec.room (n := B.tys.length + 1) (by omega)).imp (fun c s1 ⟨z, z1, z2, z3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
    have z2 : c.toNat = x.top := z2.trans y2
    have hct : x.top ≤ c.toNat / 8 * 8 := by have := x.t8; omega
    have xz : x.Lt x.top GrZ (GrS B off) z := xy.trans ((y.le_dec (k := x.top)).trans z1 (Nat.le_of_eq y2.symm)).ltN (Nat.le_refl _)
    refine wp_seqS (rd_zero z (by omega) z3 (fun _ _ => rfl) fun s2 u u1 u2 u3 => wp_popS ?_)
    have xu : x.Lt x.top GrZ (GrS B off) u := xz.trans ((u1 NoW).mono hct fun _ h => h).ltN (Nat.le_refl _)
    have uT : u.Tab off B := xu.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnc
    have uM : u.Mem B.names := xu.le.mem hM fun q hq h => by
      rcases hq with hq | hq
      · have := ownIm h
        rcases hq with rfl | rfl | rfl <;> (revert this; decide)
      · exact h.ntb.1 hq
    have uL : u.Ls (s2.mem 292057776184) (B.lps.map .param) := by
      rw [xu.cel (q := 292057776184) (by unfold Pst; decide) (by unfold TbA; decide) (by unfold GrZ; decide)]; exact xu.le.lvs hL
    refine wp_seqS (gr_cnt u uT uM uL u3 hct xu.top fun s3 a a1 a2 a3 => wp_popS ?_)
    refine wp_seqS (gr_off a hnt hnc hpl a3 hct (Nat.le_trans xu.top a1.top) fun s4 b b1 b2 b3 b4 => ?_)
    have hTC : (292066164736 : W) = 292058824704 ∨ (292066164736 : W) = 292059873280 ∨ (292066164736 : W) = 292066164736 := .inr (.inr rfl)
    have hT0 : (292058824704 : W) = 292058824704 ∨ (292058824704 : W) = 292059873280 ∨ (292058824704 : W) = 292066164736 := .inl rfl
    have b5 : ColF C s4.mem 292066164736 48 B.cts.length fun j => posW (B.cm j) := a2.move b1 hTC hnc (fun q => absurd rfl q) (by decide) fun i hi q => by
      have a1 := (row_num (T := 292066164736) (i := i) (o := 48) hTC (by omega) (fun q => absurd rfl q) (by decide)).1
      have a0 : (292066164736 : W).toNat = 292066164736 := rfl
      rcases q with ⟨a, a2, a3⟩ | ⟨a, a2, a3⟩ <;> omega
    refine wp_seqS (gr_put b hnt hnc hof b5 b4 hct (Nat.le_trans (Nat.le_trans xu.top a1.top) b1.top) fun s5 d d1 d2 => ?_)
    have hgl : gpo B.cm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
    have d5 : ColF C s5.mem 292066164736 48 B.cts.length fun j => posW (B.cm j) := b5.move d1 hTC hnc (fun q => absurd rfl q) (by decide) (PolS.not_row hTC hnc (fun q => absurd rfl q) (by decide))
    have d6 := b2.move d1 hT0 (by omega) (fun _ => hnt) (by decide) (PolS.not_row hT0 (by omega) (fun _ => hnt) (by decide))
    have d7 := b3.move d1 hT0 (by omega) (fun _ => hnt) (by decide) (PolS.not_row hT0 (by omega) (fun _ => hnt) (by decide))
    obtain ⟨e6, t, t1, t2⟩ := d.wcel (a := 292057776264) (nw (off + gpo B.cm B.cts.length B.tys.length) - nw off) (by decide) (by decide)
    refine wp_upd e6 ?_
    obtain ⟨e7, r, r1, r2⟩ := t.wcel (a := 292057776160) (nw (off + gpo B.cm B.cts.length B.tys.length)) (by decide) (by decide)
    refine wp_upd e7 (wp_pure ?_)
    have dr : d.Lt x.top GrZ (fun _ => False) r := (((t1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inl hq)) fun _ h => h).trans
        (((r1 x.top).lt (fun q hq => by subst hq; unfold TbA; decide)).mono (Nat.le_refl _) (fun q hq => .inr (.inr hq)) fun _ h => h) (Nat.le_refl _)
    have xd : x.Lt x.top GrZ (GrS B off) d := ((xu.trans (a1.mono (Nat.le_refl _) (fun _ h => h.elim) fun _ h => .inl h) (Nat.le_refl _)).trans (b1.mono (Nat.le_refl _) (fun _ h => h.elim) fun _ h => .inr (.inl h)) (Nat.le_refl _)).trans
      (d1.mono (Nat.le_refl _) (fun _ h => h.elim) fun _ h => .inr (.inr h)) (Nat.le_refl _)
    have nF : ∀ b : W, (fun _ : W => False) b → ¬ PolS off (off + B.cts.length) b := fun _ h => h.elim
    refine hk _ r (xd.trans (dr.mono (Nat.le_refl _) (fun _ h => h) fun _ h => h.elim) (Nat.le_refl _)) ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hof⟩ <;> try rw [gm_more h1]
    · exact d5.move dr hTC hnc (fun q => absurd rfl q) (by decide) fun _ _ h => h
    · exact d6.move dr hT0 (by omega) (fun _ => hnt) (by decide) fun _ _ h => h
    · exact d7.move dr hT0 (by omega) (fun _ => hnt) (by decide) fun _ _ h => h
    · exact d2.move (Nat.le_refl _) hof dr nF
    · show upd1 (upd1 s5.mem 292057776264 (nw (off + gpo B.cm B.cts.length B.tys.length) - nw off)) 292057776160 (nw (off + gpo B.cm B.cts.length B.tys.length)) 292057776256 = _
      have p1 : Pst (292057776256 : W) := by unfold Pst; decide
      have p2 : ¬ TbA (292057776256 : W) := by unfold TbA; decide
      rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide)]
      exact (d1.cel p1 p2 id).trans ((b1.cel p1 p2 id).trans ((a1.cel p1 p2 id).trans (((u1 NoW).ps _ p1 id).trans ((z1.ps _ p1 id).trans cal))))
    · show upd1 (upd1 s5.mem 292057776264 (nw (off + gpo B.cm B.cts.length B.tys.length) - nw off)) 292057776160 (nw (off + gpo B.cm B.cts.length B.tys.length)) 292057776264 = _
      rw [upd1_ne _ _ (by decide), upd1_self, nwS (by omega), Nat.add_sub_cancel_left]
    · show upd1 (upd1 s5.mem 292057776264 (nw (off + gpo B.cm B.cts.length B.tys.length) - nw off)) 292057776160 (nw (off + gpo B.cm B.cts.length B.tys.length)) 292057776160 = _
      rw [upd1_self]

/-! ### The level of the elimination -/

/-- **Names are equal when their words are.** -/
theorem Kx.nm_iff (x : Kx V G g0 s) {w w' : W} {n n' : Name} (h : x.Nm w n) (h' : x.Nm w' n') : w = w' ↔ n = n' := by
  obtain ⟨p, rfl, p1, rfl⟩ := h
  obtain ⟨q, rfl, q1, rfl⟩ := h'
  exact ⟨fun e => by rw [nw_inj (by omega) (by omega) e], fun e => by rw [x.Q.inv.inj.name _ _ e]⟩

/-- **What is known of the elimination.** -/
structure Kx.Elm (x : Kx V G g0 s) (B : BlE) : Prop where
  lg : s.mem 292057776216 = if B.elim.isSome then 1 else 0
  el : ∀ e, B.elim = some e → x.Nm (s.mem 292057776208) e ∧ x.Lv (s.mem 292057776344) (.param e)
  no : B.elim = none → s.mem 292057776208 = 0 ∧ s.mem 292057776344 = 0

/-- The cells of the elimination. -/
def ElZ (q : W) : Prop := q = 292057776216 ∨ q = 292057776208 ∨ q = 292057776344

theorem ElZ.ntb {q : W} (h : ElZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with rfl | rfl | rfl <;> (unfold TbA TbC; decide)

/-- The first `i` names agree, and `e` is none of them. -/
def lrgOk (rs ls : List Name) (e : Name) (i : Nat) : Prop := ∀ j, j < i → rs[j]? = ls[j]? ∧ ls[j]? ≠ some e

theorem lrg_all {rs ls : List Name} {e : Name} (h : rs.length = ls.length) : lrgOk rs ls e ls.length ↔ (rs == ls && !ls.contains e) = true := by
  constructor
  · intro H
    have e1 : rs = ls := List.ext_getElem? fun j => by
      by_cases c : j < ls.length
      · exact (H j c).1
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have e2 : e ∉ ls := fun q => by
      obtain ⟨j, hj, q⟩ := List.getElem_of_mem q
      exact (H j hj).2 (by rw [List.getElem?_eq_getElem hj, q])
    simp [e1, e2]
  · intro H j hj
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at H
    obtain ⟨rfl, e2⟩ := H
    exact ⟨rfl, fun q => e2 (List.mem_of_getElem? q)⟩

theorem lrg_succ {rs ls : List Name} {e : Name} {i : Nat} (h1 : i < rs.length) (h2 : i < ls.length) : lrgOk rs ls e (i + 1) ↔ lrgOk rs ls e i ∧ rs[i] = ls[i] ∧ ls[i] ≠ e := by
  constructor
  · intro H
    have := H i (Nat.lt_succ_self _)
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    exact ⟨fun j hj => H j (by omega), Option.some.inj this.1, fun q => this.2 (by rw [q])⟩
  · rintro ⟨H, q1, q2⟩ j hj
    by_cases c : j = i
    · subst c; rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]; exact ⟨by rw [q1], fun q => q2 (Option.some.inj q)⟩
    · exact H j (by omega)

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The level of the elimination.** -/
theorem rd_elim (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (h0 : 0 < B.tys.length) (hr : 0 < B.rcs.length) (hL : x.Lps B.lps) {L : List W} {R : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Le x.top ElZ y → y.Elm B → wp (R L) Q X s') :
    wp (PM.ev (fun x => ld32 C x.mem (292059873280 + 0 <<< (6 : Nat) + 28)) fun v => PM.ev (fun s => ld32 C s.mem (292059873280 + 0 <<< (6 : Nat) + 24)) fun v_6 => PM.ev (fun x => ld64 C x.mem 292057776200) fun v_7 => PM.ev (fun x => ld64 C x.mem 292057776192) fun v_8 =>
      (PM.popS (fun vs => vs.tail.tail.tail.tail.tail.tail) ((if v = v_7 + 1 then PM.ev (fun x => ld32 C x.mem (292326211584 + v_6 <<< (2 : Nat))) fun v_9 => PM.popS List.tail (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x =>
            PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + (x.getD 0 0 + 1) <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + x.getD 0 0 <<< (2 : Nat))) fun v_10 => (if v ≠ v_10 then PM.pure (SR.norm (x.set 2 0)) else PM.pure (SR.norm x)).seqS fun x =>
              PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + x.getD 0 0 <<< (2 : Nat))) fun v => (if v = x.getD 1 0 then PM.pure (SR.norm (x.set 2 0)) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))
            (0 :: v_9 :: 1 :: v_8 :: v_7 :: (292326211584 + v_6 <<< (2 : Nat)) :: v :: L)) else PM.pure (SR.norm (0 :: 0 :: v_8 :: v_7 :: (292326211584 + v_6 <<< (2 : Nat)) :: v :: L))).seqS fun x =>
          (if x.getD 1 0 = 0 then PM.pure (SR.norm (x.set 0 0)) else PM.pure (SR.norm x)).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776216 (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776208 (x.getD 0 0))
            (PM.popS List.tail ((if x.getD 1 0 = 0 then PM.pure (SR.norm (0 :: x)) else (Nm.l_lv_mk C 4 (x.getD 0 0) 0).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x =>
              PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776344 (x.getD 0 0)) (PM.pure (SR.norm x))))))).seqS R) Q X s := by
  have hpl := hT.pll
  obtain ⟨-, -, -, -, -, -, ⟨o, n, c1, c2, c3⟩, -, -⟩ := hT.rc 0 hr
  obtain ⟨o', n', f1, f2, f3⟩ := (hT.ty 0 h0).lp
  obtain ⟨rfl, n1, n2, n3, n4, n5⟩ := c3.pl hpl
  obtain ⟨-, k1, k2, k3, k4, k5⟩ := f3.pl hpl
  have elp : B.tys[0].lps = B.lps := by unfold BlE.lps; rw [BlE.tv0 h0]; rfl
  rw [elp] at k1 k4 k5
  obtain ⟨o2, o3, o4⟩ := hL.ptr
  obtain rfl : o2 = o' := Option.some.inj (o3.symm.trans f1)
  have hel : B.elim = match B.rcs[0].lps with | e :: relps => if relps == B.lps && !B.lps.contains e then some e else none | [] => none := by
    obtain ⟨r, l, hb⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hr)
    rw [show B.rcs[0] = r from List.getElem_of_eq hb hr]
    unfold BlE.elim; rw [hb]; rfl
  refine wp_ev c2 (wp_ev c1 (wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_)))
  rw [hL.nlp, o4]
  generalize hrl : B.rcs[0].lps = rs at *
  generalize B.lps = ls at *
  generalize hP : (292326211584 + o <<< (2 : Nat) : W) = P at *
  generalize hP' : (292326211584 + o2 <<< (2 : Nat) : W) = P' at *
  refine wp_seqS (wp_popS (wp_seqM (fun vs s2 => s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∃ e' lg, vs = [e', lg, P', nw ls.length, P, nw rs.length] ++ L ∧ lg = (if B.elim.isSome then 1 else 0) ∧ ∀ e, B.elim = some e → x.Nm e' e) ?_ ?_))
  · show wp (ite (nw rs.length = nw ls.length + 1) _ _) _ _ _
    rw [nw_succ]
    refine wp_ite (fun c => ?_) fun c => wp_pure ⟨rfl, rfl, 0, 0, rfl, ?_, fun e he => ?_⟩
    · have c : rs.length = ls.length + 1 := nw_inj (by omega) (by omega) c
      cases rs with
      | nil => exact absurd c (by simp)
      | cons e rl =>
        have c : rl.length = ls.length := Nat.succ.inj c
        obtain ⟨we, w1, w2⟩ := n5 0 (Nat.zero_lt_succ _)
        refine wp_ev (by rw [← w1]; congr 1; show P = P + nw 0 <<< (2 : Nat); rw [show (nw 0 <<< (2 : Nat) : W) = 0 from rfl]; exact (BitVec.add_zero P).symm) (wp_popS ?_)
        refine wp_count (n := ls.length) (by omega) (fun i vs s2 => i ≤ ls.length ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∃ lg : W, vs = [nw i, we, lg, P', nw ls.length, P, nw (e :: rl).length] ++ L ∧ lg = if lrgOk rl ls e i then 1 else 0) (fun i vs s2 ⟨h1, _, _, lg, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
          ⟨Nat.zero_le _, rfl, rfl, 1, rfl, (ite_eq_left fun j h => absurd h (Nat.not_lt_zero _)).symm⟩
        · rintro i vs s2 hi ⟨-, m1, m2, lg, rfl, hlg⟩
          obtain ⟨a, a1, a2⟩ := n5 (i + 1) (by show i + 1 < rl.length + 1; omega)
          obtain ⟨b, b1, b2⟩ := k5 i hi
          have a2 : x.Nm a rl[i] := a2
          refine wp_ev (a := a) (by show ld32 C s2.mem (P + (nw i + 1) <<< (2 : Nat)) = _; rw [m1, nw_succ]; exact a1) (wp_ev (a := b) (by show ld32 C s2.mem (P' + nw i <<< (2 : Nat)) = _; rw [m1]; exact b1) ?_)
          refine wp_seqM (fun vs s3 => s3 = s2.dec ∧ vs = [nw i, we, if lrgOk rl ls e i ∧ rl[i] = ls[i] then 1 else 0, P', nw ls.length, P, nw (e :: rl).length] ++ L) ?_ ?_
          · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
            · rw [ite_eq_right fun z => q ((x.nm_iff a2 b2).2 z.2)]; rfl
            · have q : a = b := Classical.byContradiction q
              have q := (x.nm_iff a2 b2).1 q
              have e3 : (lrgOk rl ls e i ∧ rl[i] = ls[i]) ↔ lrgOk rl ls e i := ⟨fun z => z.1, fun z => ⟨z, q⟩⟩
              simp only [e3, hlg]
          rintro vs s3 ⟨rfl, rfl⟩
          refine wp_ev (a := b) (by show ld32 C s2.mem (P' + nw i <<< (2 : Nat)) = _; rw [m1]; exact b1) ?_
          refine wp_seqM (fun vs s3 => s3 = s2.dec ∧ vs = [nw i, we, if lrgOk rl ls e (i + 1) then 1 else 0, P', nw ls.length, P, nw (e :: rl).length] ++ L) ?_ ?_
          · have key := lrg_succ (rs := rl) (ls := ls) (e := e) (i := i) (by omega) hi
            refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
            · have q := (x.nm_iff b2 w2).1 q
              rw [ite_eq_right fun z => (key.1 z).2.2 q]; rfl
            · have q : ls[i] ≠ e := fun z => q ((x.nm_iff b2 w2).2 z)
              have : lrgOk rl ls e (i + 1) ↔ lrgOk rl ls e i ∧ rl[i] = ls[i] := key.trans ⟨fun z => ⟨z.1, z.2.1⟩, fun z => ⟨z.1, z.2, q⟩⟩
              simp only [this]
          rintro vs s3 ⟨rfl, rfl⟩
          exact wp_pure ⟨hi, m1, m2, _, by show (nw i + 1) :: _ = _; rw [nw_succ]; rfl, rfl⟩
        · rintro vs s2 ⟨-, m1, m2, lg, rfl, hlg⟩
          have key := lrg_all (rs := rl) (ls := ls) (e := e) c
          have hel : B.elim = if (rl == ls && !ls.contains e) = true then some e else none := hel
          refine ⟨m1, m2, we, lg, rfl, ?_, fun e' he => ?_⟩
          · rw [hlg, hel]
            by_cases d : (rl == ls && !ls.contains e) = true
            · rw [ite_eq_left (key.2 d), ite_eq_left d]; rfl
            · rw [ite_eq_right fun z => d (key.1 z), ite_eq_right d]; rfl
          · rw [hel] at he
            split at he
            · cases he; exact w2
            · exact nomatch he
    all_goals
      have non : B.elim = none := by
        rw [hel]
        cases rs with
        | nil => rfl
        | cons e rl =>
          refine ite_eq_right fun d => c ?_
          simp only [Bool.and_eq_true, beq_iff_eq] at d
          rw [d.1]; rfl
    · rw [non]; rfl
    · rw [non] at he; exact nomatch he
  rintro vs s2 ⟨m1, m2, e', lg, rfl, hlg, he⟩
  refine wp_seqM (fun vs s3 => s3 = s2 ∧ ∃ e'', vs = [e'', lg, P', nw ls.length, P, nw rs.length] ++ L ∧ (∀ e, B.elim = some e → x.Nm e'' e) ∧ (B.elim = none → e'' = 0)) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, 0, rfl, fun e h => ?_, fun _ => rfl⟩) fun q => wp_pure ⟨rfl, e', rfl, he, fun h => ?_⟩
    · have q : lg = 0 := q
      rw [hlg, h] at q; exact absurd (show (1 : W) = 0 from q) (by decide)
    · exact absurd (show lg = 0 by rw [hlg, h]; rfl) q
  rintro vs s3 ⟨rfl, e'', rfl, he, hz⟩
  obtain ⟨z, z1⟩ : ∃ z : Kx V G g0 s3, ∀ k Z, x.Le k Z z := ⟨x.still m1 m2, fun _ _ => x.le_still m1 m2⟩
  obtain ⟨e1, y, y1, y2⟩ := z.wcel (a := 292057776216) lg (by decide) (by decide)
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2⟩ := y.wcel (a := 292057776208) e'' (by decide) (by decide)
  refine wp_upd e2 (wp_popS ?_)
  have xu : x.Le x.top ElZ u := ((z1 x.top ElZ).trans ((y1 x.top).mono (Nat.le_refl _) fun _ => .inl) (Nat.le_refl _)).trans ((u1 x.top).mono (Nat.le_refl _) fun _ h => .inr (.inl h)) (Nat.le_refl _)
  refine wp_seqM (fun vs s4 => ∃ (t : Kx V G g0 s4) (l : W), vs = [l, e'', lg, P', nw ls.length, P, nw rs.length] ++ L ∧ u.Le u.top NoW t ∧ (∀ e, B.elim = some e → t.Lv l (.param e)) ∧ (B.elim = none → l = 0)) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨u, 0, rfl, .refl _, fun e h => ?_, fun _ => rfl⟩) fun q => ?_
    · have q : lg = 0 := q
      rw [hlg, h] at q; exact absurd (show (1 : W) = 0 from q) (by decide)
    · cases hb : B.elim with
      | none => exact absurd (show lg = 0 by rw [hlg, hb]; rfl) q
      | some e =>
        refine u.call (u.dec.lvp ((u.le_dec (k := 0) (Z := NoW)).nm (xu.nm (he e hb)))) fun l s4 t t1 hl => wp_pure ⟨t, l, rfl, t1, fun e2 h => ?_, fun h => nomatch h⟩
        cases h; exact hl
  rintro vs s4 ⟨t, l, rfl, t1, t2, t3⟩
  obtain ⟨e3, v, v1, v2⟩ := t.wcel (a := 292057776344) l (by decide) (by decide)
  refine wp_upd e3 (wp_pure ?_)
  have tv := v1 0
  have q216 : (upd1 s4.mem 292057776344 l) 292057776216 = lg := by
    rw [upd1_ne _ _ (by decide), t1.ps _ (by unfold Pst; decide) id]
    show upd1 (upd1 s3.mem 292057776216 lg) 292057776208 e'' 292057776216 = lg
    rw [upd1_ne _ _ (by decide), upd1_self]
  have q208 : (upd1 s4.mem 292057776344 l) 292057776208 = e'' := by
    rw [upd1_ne _ _ (by decide), t1.ps _ (by unfold Pst; decide) id]
    exact upd1_self (upd1 s3.mem 292057776216 lg) 292057776208 e''
  have q344 : (upd1 s4.mem 292057776344 l) 292057776344 = l := upd1_self _ _ _
  refine hk _ v ((xu.trans t1.no xu.top).trans ((v1 x.top).mono (Nat.le_refl _) fun _ h => .inr (.inr h)) (Nat.le_refl _)) ⟨q216.trans hlg, fun e h => ⟨?_, ?_⟩, fun h => ⟨q208.trans (hz h), q344.trans (t3 h)⟩⟩
  · show v.Nm ((upd1 s4.mem 292057776344 l) 292057776208) e
    rw [q208]; exact tv.nm (t1.nm (xu.nm (he e h)))
  · show v.Lv ((upd1 s4.mem 292057776344 l) 292057776344) _
    rw [q344]; exact tv.lv (t2 e h)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gr_one
#print axioms ConPanqueque.Lift.Front.rd_grp
#print axioms ConPanqueque.Lift.Front.rd_elim
