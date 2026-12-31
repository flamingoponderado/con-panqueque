import ConPanqueque.Lift.Trial.BkKa

/-!
# Trial: the names of the recursors, in the state of the block

**`Kx.Nt`**: the names' table is there; **`Kx.NmX`**: a name of the export.  **`Kx.nameIs`**, **`Kx.nameRec`**, **`Kx.namePre`**: its last component and its prefix.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem sby_utf (y : String) : Txt.sby y = y.toUTF8.data.toList := by rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode]; rfl

/-- The rows and the bytes of the names are none of the words that the block checker changes. -/
theorem nmRow_sep {q : W} (h1 : 115964116992 ≤ q.toNat) (h2 : q.toNat < 119185342464) : AreaG q ∧ ¬ QuW q ∧ ¬ VolA q := by
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · unfold AreaG; omega
  · rcases z with z | z | z | z | z
    · have z := z.1; unfold NW at z; omega
    · have := z.num'; omega
    · omega
    · omega
    · omega
  · rcases z with z | z | z | z
    · unfold BvW at z; omega
    · rcases z with (z | (z | z) | z) | z
      · have := z.num; omega
      · have := rwOwn_num z; omega
      · have := pnOwn_num z; omega
      · omega
      · subst z; revert h1; decide
    · unfold BuW at z; omega
    · unfold StX at z; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The names' table.** -/
def Kx.Nt (x : Kx V G g0 s) : Prop := ∃ K A e, Txt.NmQ s.mem G.nnm K A e ∧ Txt.NmD K G.nnm x.Q.fs.atoms.name

theorem Kx.Le.nt {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (h : x.Nt) : y.Nt := by
  obtain ⟨K, A, e, h1, h2⟩ := h
  refine ⟨K, A, e, h1.frame fun q q1 q2 => ?_, by rw [hl.q.name]; exact h2⟩
  obtain ⟨a, b, c⟩ := nmRow_sep q1 q2
  exact hl.q.mem q b c a

/-- **The word `w` is the name `n` of the export**, not the anonymous one. -/
def Kx.NmX (x : Kx V G g0 s) (w : W) (n : Name) : Prop := ∃ j, w = nw j ∧ 1 ≤ j ∧ j < G.nnm ∧ x.Q.fs.atoms.name j = n

theorem Kx.Le.nmX {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {w : W} {n : Name} (h : x.NmX w n) : y.NmX w n := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  exact ⟨j, h1, h2, h3, by rw [hl.q.name]; exact h4⟩

theorem Kx.NmX.nm {x : Kx V G g0 s} {w : W} {n : Name} (h : x.NmX w n) (hN : x.Nt) : x.Nm w n := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  obtain ⟨K, A, e, t, -⟩ := hN
  exact ⟨j, h1, by have := t.n1; omega, h4⟩

theorem Kx.Nm.x {x : Kx V G g0 s} {w : W} {n : Name} (h : x.Nm w n) (h0 : w ≠ 0) (hb : w.toNat < G.nnm) : x.NmX w n := by
  obtain ⟨j, rfl, h2, h3⟩ := h
  rw [nw_toNat (by omega)] at hb
  exact ⟨j, rfl, Nat.pos_of_ne_zero fun e => h0 (by subst e; rfl), hb, h3⟩

/-- A word is one name. -/
theorem Kx.Nm.uniq {x : Kx V G g0 s} {w : W} {n n' : Name} (h : x.Nm w n) (h' : x.Nm w n') : n = n' := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨j', h1', h2', h3'⟩ := h'
  obtain rfl : j = j' := nw_inj (by omega) (by omega) (h1.symm.trans h1')
  exact h3.symm.trans h3'

/-- **`ix_name_is`** with `rec`. -/
theorem Kx.nameIs (x : Kx V G g0 s) (hN : x.Nt) {w : W} {n : Name} (h : x.NmX w n) : wp (Nm.l_ix_name_is C w 3 6514034) (x.Rd fun r => r ≠ 0 → ∃ T, n = .str T "rec") X s := by
  obtain ⟨j, rfl, h1, h2, rfl⟩ := h
  obtain ⟨K, A, e, t, d⟩ := hN
  refine Txt.nameIsR_wp G.hA t h1 h2 fun y r hy hr => ⟨fun r0 => ?_, hy.1, hy.2⟩
  have j1 : j ≠ 1 := fun c => by
    subst c
    exact absurd (Txt.Cmpt.str.inj ((d.k1 h2).symm.trans (hr r0))) (by decide)
  have := (d.st j (by omega) h2).2
  rw [hr r0] at this
  obtain ⟨y, e1, e2⟩ := this
  obtain rfl : "rec" = y := Txt.sby_inj ((show Txt.sby "rec" = Txt.recB by decide).trans e1)
  exact ⟨_, e2⟩

/-- **`ix_name_rec_n`**. -/
theorem Kx.nameRec (x : Kx V G g0 s) (hN : x.Nt) {w : W} {n : Name} (h : x.NmX w n) {k : Nat} (hk : k < 2 ^ 32) : wp (Nm.l_ix_name_rec_n C w (nw k)) (x.Rd fun r => r ≠ 0 → ∃ T, n = .str T s!"rec_{k}") X s := by
  obtain ⟨j, rfl, h1, h2, rfl⟩ := h
  obtain ⟨K, A, e, t, d⟩ := hN
  refine Txt.nameRecN_wp G.hA t h1 h2 hk fun y r hy hr => ⟨fun r0 => ?_, hy.1, hy.2⟩
  have j1 : j ≠ 1 := fun c => by
    subst c
    have k := (d.k1 h2).symm.trans (hr r0)
    rw [← recN_bytes, ← sby_utf] at k
    exact Txt.sby_ne _ (Txt.Cmpt.str.inj k)
  have := (d.st j (by omega) h2).2
  rw [hr r0, ← recN_bytes, ← sby_utf] at this
  obtain ⟨y, e1, e2⟩ := this
  obtain rfl := Txt.sby_inj e1
  exact ⟨_, e2⟩

/-- **`ix_name_prefix`**. -/
theorem Kx.namePre (x : Kx V G g0 s) (hN : x.Nt) {w : W} {n : Name} (h : x.NmX w n) : wp (Nm.l_ix_name_prefix C w) (x.Rd fun r => ∀ T y, n = .str T y → x.Nm r T) X s := by
  obtain ⟨j, rfl, h1, h2, rfl⟩ := h
  obtain ⟨K, A, e, t, d⟩ := hN
  have hn := t.n1
  refine Txt.nameP_wp G.hA t h1 h2 ⟨fun T y e => ?_, rfl, rfl⟩
  have j1 : j ≠ 1 := fun c => by subst c; exact nomatch d.z.symm.trans e
  obtain ⟨p1, p2⟩ := d.st j (by omega) h2
  refine ⟨(K j).1, rfl, by omega, ?_⟩
  generalize (K j).2 = c at p2
  cases c with
  | str l => obtain ⟨y', -, e2⟩ := p2; exact (Name.str.inj (e2.symm.trans e)).1
  | num v => exact nomatch (show x.Q.fs.atoms.name j = _ from p2).symm.trans e

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.nameRec
#print axioms ConPanqueque.Lift.Front.Kx.namePre
#print axioms ConPanqueque.Lift.Front.Kx.Le.nt
