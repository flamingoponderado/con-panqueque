import ConPanqueque.Lift.Trial.Rk3Ax
import ConPanqueque.Lift.Trial.IbP1

/-!
# Trial: an inductive block's line, read again

The reader of a block is the same in both readings (`IbK`); in the second one an expression is looked up among the record's pairs.  **`Rw3.ibK`**: what it is given then.  **`Rw3.r_ind`**: if it comes to an end, the record is a block, and the arrays hold it: a record of another kind is not taken for a block, whatever its row says.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State)

variable {σ : Type}

/-- The words that the second reading of a block writes. -/
def F3w (q : W) : Prop := RcS q ∨ IdW q ∨ q.toNat = 68719479192

/-- The lookups can go on, and the pairs are as they were. -/
def J3 (m0 : W → W) (b e : Nat) (_ : List Nat) (s : St σ) : Prop := P3 s.mem b e ∧ ∀ j, b ≤ j → j < e → s.mem (pxA j) = m0 (pxA j)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {s : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration}

/-- What the reader of a block is given, in the last phase. -/
theorem Rw3.ibK (h : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) :
    IbK C X F3w (nw a) (l.length + 65) (l.length + 1) s (XpB s.mem k (k + (dcEs d).length)) (J3 s.mem k (k + (dcEs d).length)) (fun q => q.toNat = 68719479192) := by
  have t := h.rcC R.hE
  have cp := h0.cap
  have h1 := h.hi; have h2 := h.lo
  have an : (nw a).toNat = a := nw64 (by omega)
  refine ⟨⟨t.A, t.P, t.cap, t.dec, t.ok, fun q hq c => ?_, t.zn, t.z0, .inl (.inl rfl)⟩, fun q c => .inl c, fun q c => .inr (.inl c), h0.nn, fun q c => ?_, fun u w q => h.nmb u w (Nat.lt_of_lt_of_le q.lt h0.nn) q.rd, fun q c => ⟨.inr (.inr c), ?_, ?_⟩,
    fun es s1 s2 hj hf o => ?_, fun es s1 i Q hj _ ha hK => ?_⟩
  · unfold InR at hq
    rcases c with c | c | c
    · have := c.num; omega
    · unfold IdW at c; omega
    · omega
  · rcases c with c | c | c
    · have := c.num; omega
    · unfold IdW at c; omega
    · omega
  · intro d; have := d.num; omega
  · intro d; unfold IdW at d; omega
  · obtain ⟨p, u⟩ := hj
    have o' : ∀ q : W, q.toNat < 68719479248 ∨ q.toNat = 68719483144 ∨ 295279001600 ≤ q.toNat → s2.mem q = s1.mem q := fun q hq => o q (by
      rintro (c | c)
      · have := c.num; omega
      · unfold IdW at c; omega)
    refine ⟨⟨by rw [o' _ (by decide)]; exact p.nn, (o' _ (by decide)).trans p.mode, (o' _ (by decide)).trans p.xb, (o' _ (by decide)).trans p.xe, ?_, p.cap, (o' _ (by decide)).trans p.ph⟩,
      fun j j1 j2 => (o' _ (by have := pxA_nat (k := j) (by omega); omega)).trans (u j j1 j2)⟩
    obtain ⟨x, x1, x2, x3⟩ := p.xp
    exact ⟨x, x1, x2, (o' _ (by decide)).trans x3⟩
  · obtain ⟨p, u⟩ := hj
    refine P3S.exp (m0 := s1.mem) ⟨p, fun _ _ => rfl⟩ R.hA (R.hE 1) fun w s2 x1 x2 x3 x4 => ?_
    obtain ⟨j, j1, j2, j3, j4⟩ := x1
    rw [u j j1 j2] at j3 j4
    refine hK w s2 ⟨j, j1, j2, j3, j4⟩ ?_ ⟨x2.p, fun i i1 i2 => (x4 _ (by have := pxA_nat (k := i) (by omega); omega)).trans (u i i1 i2)⟩ x3 fun q hq => x4 q hq
    rw [j4, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

set_option maxRecDepth 8000 in
/-- **A line that is read as a block is one.** -/
theorem Rw3.r_ind {Q : W → St σ → Prop} (h : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length))
    (hQ : ∀ cts rcs tys nrl pc s2, d = .ind tys cts rcs → IbI C F3w s (XpB s.mem k (k + (dcEs d).length)) (J3 s.mem k (k + (dcEs d).length)) ⟨cts, rcs, tys, blkEs cts rcs tys, nrl, nrl, pc, pc⟩ s2 →
      wp (Fd C Nm.prog (nm [105, 110, 100, 95, 100, 101, 99, 108]) []) (fun _ => Q (nw a + nw (l.length + 1))) X s2.dec) : wp (Nm.l_fe_r_ind C (nw a)) Q X s := by
  refine r_ind_wp (h.ibK h0) ⟨h0, fun _ _ _ => rfl⟩ fun l' cts rcs tys nrl pc s2 hl hi => ?_
  obtain ⟨rfl, e⟩ := lnAt_uniq h.ln hl
  exact hQ cts rcs tys nrl pc s2 (LineRec.decl.inj e).symm hi

set_option maxRecDepth 8000 in
/-- A record of another kind is not read as a block. -/
theorem Rw3.no_ind {Q : W → St σ → Prop} (h : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) (hd : ∀ tys cts rcs, d ≠ .ind tys cts rcs) : wp (Nm.l_fe_r_ind C (nw a)) Q X s :=
  h.r_ind h0 fun cts rcs tys _ _ _ e _ => absurd e (hd tys cts rcs)

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Rw3.r_ind
#print axioms ConPanqueque.Lift.Front.Rw3.no_ind
