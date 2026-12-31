import ConPanqueque.Lift.Trial.RegCls
import ConPanqueque.Lift.Trial.EngLater

/-!
# Trial: what the reset of a region needs, from the engine's invariant

**`region_pre`**: the three stores with 4-byte slots lie in their windows and are zero when they are empty; the memo tables are tables. **`kept_of_big`**: the numbers.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (IdxAt Two ZeroFrom slot4 slot4_succ addK cell Memo MemoFlat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State VRec FRec NEnt)

variable {σ : Type}

/-- An index without entries is zero. -/
theorem idx_zero {ι : Type} {C : Ctx} {m : W → W} {d b : W} {bits : Nat} {e : ι → W} {slots : List (Option ι)} (h : IdxAt C m d b bits e slots)
    (hz : ∀ (j : Nat) x, slots[j]? ≠ some (some x)) (a : W) (a1 : a.toNat % 8 = 0) (a2 : b.toNat ≤ a.toNat) (a3 : a.toNat < b.toNat + 4 * 2 ^ bits) : m a = 0 := by
  have hf := h.fits
  have hal := h.al
  have hbp := h.bits_pos
  have he : 2 ^ bits = 2 * 2 ^ (bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hs : ∀ k, (slot4 b k) = b + BitVec.ofNat 64 (4 * k) := fun _ => rfl
  have ea : a = slot4 b ((a.toNat - b.toNat) / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [hs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have rz : ∀ j, j < 2 ^ bits → ld32 C m (slot4 b j) = some 0 := fun j hj => by
    cases q : slots[j]? with
    | none => have := List.getElem?_eq_none_iff.mp q; rw [h.len] at this; omega
    | some o =>
      cases o with
      | none => exact h.rd j none q
      | some x => exact absurd q (hz j x)
  have r1 := rz ((a.toNat - b.toNat) / 4) (by omega)
  have r2 := rz ((a.toNat - b.toNat) / 4 + 1) (by omega)
  rw [← slot4_succ, ← ea] at r2
  rw [← ea] at r1
  rw [Big.join_eq a1 (by omega) r1 r2]; decide

/-- A store with 4-byte slots in its window. -/
theorem tab4_of {ι : Type} {C : Ctx} {m : W → W} {d p b nb : W} {bits cap n : Nat} {e : ι → W} {slots : List (Option ι)} (h : Two C m d b nb bits cap) (hc : cap = 28)
    (hi : IdxAt C m d b bits e slots) (hn : m (d + 24) = BitVec.ofNat 64 n) (hl : n < 2 ^ (bits - 1)) (hz : n = 0 → ∀ (j : Nat) x, slots[j]? ≠ some (some x))
    (w1 : p.toNat ≤ b.toNat ∧ b.toNat ≤ p.toNat + 2 ^ 30) (w2 : p.toNat ≤ nb.toNat ∧ nb.toNat ≤ p.toNat + 2 ^ 30) : T64.Tab4 C m d p 28 n := by
  subst hc
  refine ⟨b, nb, bits, h, hn, hl, fun h0 a a1 a2 a3 => ?_, ?_⟩
  · by_cases q : a.toNat < b.toNat + 4 * 2 ^ bits
    · exact idx_zero hi (hz h0) a a1 (by omega) q
    · exact h.z1 a a1 (by omega) a3
  · have := h.ap; unfold Memo.Apart at this; omega

theorem ld64_some {C : Ctx} {m : W → W} {a w : W} (h : ld64 C m a = some w) : m a = w := by
  unfold ld64 at h
  split at h
  · exact Option.some.inj h
  · exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : NM.L2.LvlCmp} {ch : W} {e : List Ent}

/-- **The tables before a reset.** -/
theorem region_pre (h : EPre (lvlSvc hctx hD hX slot S) (tb C hD S Lp Rl nn slot cmp ch e) nn ty b s I fs) :
    ∃ nv nf ne, Region.Pre C s.mem nv nf ne := by
  obtain ⟨⟨cells, hP, hFt⟩, -, hJ⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, -⟩, -⟩, hpr⟩, hfy⟩, hch⟩, hsub⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hJ
  obtain ⟨V, F, hM⟩ := hP.evm.mach
  have v := hM.st.val
  have f := hM.st.fra
  obtain ⟨g, ⟨M, nb, cap, r1, r2, r3, r4, -⟩, -, -⟩ := hM.memo
  have hR : Reps C s.mem fs.atoms := hP.evm.lvl.1
  have vn : s.mem 68719477768 = BitVec.ofNat 64 V.n := v.nxt
  have vn0 := v.n0
  have vn1 := v.n1
  have evn : (s.mem 68719477768).toNat = V.n := by rw [vn, BitVec.toNat_ofNat]; omega
  refine ⟨_, _, _, {
    vt := tab4_of v.two v.lb.win.1 v.idx v.cnt hM.st.sv (fun h0 j x q => T64.load_zero (v.room.trans h0) j x q) v.lb.win.2 v.lnb.win.2
    ft := tab4_of f.two f.lb.win.1 f.idx f.cnt hM.st.sf (fun h0 j x q => T64.load_zero (f.room.trans h0) j x q) f.lb.win.2 f.lnb.win.2
    ev := tab4_of r3 r4.win.1 r1.idx (ld64_some r1.cnt) r2 (fun h0 j x q => by have := (r1.ids x).mp ⟨j, q⟩; omega) r4.win.2.2.1 r4.win.2.2.2
    tabs := fun t ht => ⟨?_, fun q => nomatch q⟩
    vn0 := by rw [evn]; omega
    vn1 := by rw [evn]; omega
    first := fun e => absurd e hP.evm.kv.1.2.2 }⟩
  simp only [Region.allTabs, Region.regTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨q, h1, -⟩ := hR.ml; exact ⟨q, h1⟩
  · obtain ⟨q, h1, -⟩ := hR.mls; exact ⟨q, h1⟩
  · obtain ⟨q, -, h1, -⟩ := hsub; exact ⟨q, h1⟩
  · obtain ⟨q, h1, -⟩ := hFt.tab; exact ⟨q, h1⟩
  · obtain ⟨q, -, -, h1, -⟩ := hfy.org; exact ⟨q, h1⟩
  · obtain ⟨-, q, -, -, h1, -⟩ := hpr.map; exact ⟨q, h1⟩
  · obtain ⟨q, h1, -⟩ := hch.map; exact ⟨q, h1⟩
  · obtain ⟨q, h1, -⟩ := hty.gua; exact ⟨q, h1⟩
  · obtain ⟨q, -, -, h1, -⟩ := hpr.map; exact ⟨_, h1 true⟩
  · obtain ⟨q, -, -, h1, -⟩ := hpr.map; exact ⟨_, h1 false⟩
  · obtain ⟨q, h1, -⟩ := hty.tyi; exact ⟨q, h1⟩
end

/-! ### The numbers -/

/-- The words of the limbs, as they are. -/
noncomputable def limbs (C : Ctx) (m : W → W) (j : Nat) : Option W := ld32 C m (317827579904 + BitVec.ofNat 64 (4 * j))

theorem kept_of_big {C : Ctx} {m : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (h : Big.BigC C m N off L keep) :
    Big.Kept C off (fun i => (L i).length) (fun i => (Big.bhash (L i)).toNat) keep N (limbs C m) m :=
  ⟨N, ⟨by have := h.rep.n0; have := h.rep.kn; omega, Nat.le_refl _⟩, h.rep, fun _ _ => rfl⟩
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.region_pre
#print axioms ConPanqueque.Lift.Stores.kept_of_big
