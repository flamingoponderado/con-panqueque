import ConPanqueque.Lift.Trial.ExTab
import ConPanqueque.Lift.Trial.BkKc

/-!
# Trial: what the walk reads and does not change

**`Kx.Wx`**: the block's counts and names, the sort, the query context, the members' map and index counts, the images of
the members' holes, the recorded blocks (`caps.all`) of the stored families.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The entry `v` records the block `l`** of the family `I`. -/
def Kx.AllAt (x : Kx V G g0 s) (v : W) (I : Name) (l : List Name) : Prop :=
  (v = 0 ∧ mates I l = []) ∨ (v ≠ 0 ∧ ∃ o : Nat, v = nw o ∧ o + l.length + 1 ≤ 2 ^ 26 ∧ ld32 C s.mem (293399953408 + nw o <<< (2 : Nat)) = some (nw l.length) ∧
    ∀ j (h : j < l.length), ∃ w, ld32 C s.mem (293399953408 + nw (o + 1 + j) <<< (2 : Nat)) = some w ∧ x.Nm w l[j])

/-- **The recorded blocks** of the stored families. -/
def Kx.Als (x : Kx V G g0 s) : Prop := ∃ f : W → W, (s.mem 68719478624 = 0 ∨ T64.Map64 C s.mem iaT.d iaT.p iaT.cap f) ∧
  ∀ j cv caps, j < 2 ^ 27 → G.env.find? (x.Q.fs.atoms.name j) = some (.indInfo cv caps) → x.AllAt (if s.mem 68719478624 = 0 then 0 else f (nw j)) (x.Q.fs.atoms.name j) caps.all ∧ j ≠ 0

theorem Kx.Le.als {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) (hZ : ∀ q, Z q → ¬ IaW q) (ha : x.Als) : y.Als := by
  obtain ⟨f, h1, h2⟩ := ha
  have ps : ∀ q, IaW q → s'.mem q = s.mem q := fun q hq => h.ps q (by
    rcases hq with q1 | rfl | q1
    · have := ownIa q1; unfold Pst; omega
    · unfold Pst; decide
    · unfold Pst; omega) fun z => hZ q z hq
  have e0 := ps 68719478624 (.inr (.inl rfl))
  refine ⟨f, ?_, fun j cv caps hj hf => ?_⟩
  · rw [e0]; exact h1.imp id fun h1 => h1.frame (iaLay G.hA) fun a ha => ps a (.inl ha)
  · rw [h.q.name] at hf ⊢
    obtain ⟨h3, h4⟩ := h2 j cv caps hj hf
    refine ⟨?_, h4⟩
    rw [e0]
    refine h3.imp id fun ⟨v0, o, k1, k2, k3, k4⟩ => ⟨v0, o, k1, k2, ?_, fun i hi => ?_⟩
    · have a1 : (293399953408 + nw o <<< (2 : Nat) : W).toNat = 293399953408 + 4 * o := by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293399953408 : W).toNat = 293399953408 from rfl]; omega
      have := align8_toNat (293399953408 + nw o <<< (2 : Nat) : W)
      exact (ld32_congr (by omega) (ps _ (.inr (.inr (by omega))))).trans k3
    · obtain ⟨w, w1, w2⟩ := k4 i hi
      have a1 : (293399953408 + nw (o + 1 + i) <<< (2 : Nat) : W).toNat = 293399953408 + 4 * (o + 1 + i) := by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293399953408 : W).toNat = 293399953408 from rfl]; omega
      have := align8_toNat (293399953408 + nw (o + 1 + i) <<< (2 : Nat) : W)
      exact ⟨w, (ld32_congr (by omega) (ps _ (.inr (.inr (by omega))))).trans w1, h.nm w2⟩

/-- The address of the index count of a member. -/
def niA (i : Nat) : W := 292058824704 + nw i <<< (6 : Nat) + 12

/-- **What the walk reads and does not change.** -/
structure Kx.Wx (x : Kx V G g0 s) (ctx : NestCtx) (q : QCtx) (T : Nat → Expr) : Prop where
  z0 : x.S0
  wc : x.Wc
  nn : x.Nn ctx.names ctx.nP
  lt : ctx.names.length ≤ 2 ^ 14
  np : ctx.nP < 65536
  st : x.Lv (s.mem 292057776224) ctx.sort
  qb : ∃ p Lp, QB x q T p (s.mem 292057776192) (s.mem 292057776200) Lp ∧ nms x.Q.fs.atoms Lp = ctx.lps
  ri : ∀ p : W, p.toNat % 8 = 0 → 293265735680 ≤ p.toNat → p.toNat ≤ 293332844544 → x.Him ctx.nP ctx.names.length p 0 (nestHoleImg ctx [])
  ni : ∀ i, i < ctx.names.length → ld32 C s.mem (niA i) = some (nw (ctx.nIdxs.getD i 0)) ∧ ctx.nIdxs.getD i 0 < 2 ^ 32
  mb : x.Mem ctx.names
  bd : s.mem 292057776304 = if ctx.bound then 1 else 0
  al : x.Als

/-- The walk does not write what a query reads, nor the recorded blocks. -/
theorem WkZ.nqb {t : Nat} {q : W} (h : WkZ t q) : ¬ QbW q ∧ ¬ IaW q := by
  have h := (h.mono (Nat.zero_le t)).num
  refine ⟨fun a => ?_, fun a => ?_⟩
  · unfold QbW PoW at a
    rcases a with a | a | a | a | a | a | a
    iterate 5 (rw [a] at h; revert h; decide)
    · have := ownIm a; omega
    · omega
  · unfold IaW at a
    rcases a with a | a | a
    · have := ownIa a; omega
    · rw [a] at h; revert h; decide
    · omega

/-- **It stays.** -/
theorem Kx.Wx.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} (h : x.Wx ctx q T) {k t : Nat} (hl : x.Le k (WkZ t) y) (hk : x.top ≤ k) : y.Wx ctx q T := by
  have cel : ∀ a : W, Pst a → ¬ WkZ t a → s'.mem a = s.mem a := fun a h1 h2 => hl.ps a h1 h2
  have nk : ∀ a : W, (292057776128 ≤ a.toNat ∧ a.toNat < 292057776384) ∨ (292058824704 ≤ a.toNat ∧ a.toNat < 292059873280) → ¬ WkZ t a := fun a ha z => by have := z.num; omega
  have e1 := cel 292057776224 (by unfold Pst; decide) (nk _ (by decide))
  have e2 := cel 292057776192 (by unfold Pst; decide) (nk _ (by decide))
  have e3 := cel 292057776200 (by unfold Pst; decide) (nk _ (by decide))
  have e4 := cel 292057776304 (by unfold Pst; decide) (nk _ (by decide))
  refine ⟨hl.s0 (fun z => z.nqb.1 (.inr (.inr (.inr (.inr (.inl rfl)))))) h.z0, hl.wc h.wc, h.nn.le hl hk fun a z => ?_, h.lt, h.np, by rw [e1]; exact hl.lv h.st, ?_, fun p p1 p2 p3 => hl.him (fun a z => ⟨fun q => nk a (.inl (by omega)) z, by omega⟩) (h.ri p p1 p2 p3) hk, fun i hi => ?_, hl.mem h.mb fun a z => z.phw.2.1, by rw [e4]; exact h.bd, hl.als (fun a z => z.nqb.2) h.al⟩
  · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact nk _ (by decide) z)
  · rw [e2, e3]; obtain ⟨p, Lp, h1, h2⟩ := h.qb; exact ⟨p, Lp, h1.move hl hk fun a z => z.nqb.1, by rw [← h2]; unfold nms; rw [hl.q.name]⟩
  · have hi' := Nat.lt_of_lt_of_le hi h.lt
    have a1 : (niA i).toNat = 292058824704 + 64 * i + 12 := by
      unfold niA; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (292058824704 : W).toNat = 292058824704 from rfl, show (12 : W).toNat = 12 from rfl]; omega
    have := align8_toNat (niA i)
    refine ⟨(hl.half (by omega) (by omega) fun a z => ?_).trans (h.ni i hi).1, (h.ni i hi).2⟩
    have := z.num; omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Wx.move
