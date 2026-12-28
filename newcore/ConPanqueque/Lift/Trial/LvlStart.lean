import ConPanqueque.Lift.Trial.LvlSvc

/-!
# Trial: the level store at the start

**`Reps.start`**: what `lvl_init` leaves in zeroed memory is the store of one level (zero), one list (empty) and one instance (the
identity).  So the invariant of the level store is not empty.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- The atoms at the start, whatever the names will be; no literal is in use. -/
def atoms0 (name : Nat → Name) (lit : Nat → Nat → Literal) : Atoms :=
  ⟨1, fun _ => .zero, 1, fun _ => [], 1, fun _ => NM.Inst.id, name, lit, fun _ _ => False⟩

theorem ld32_val {C : Ctx} {m : W → W} {a v : W} (hd : C.dom (align8 a) = true) (hv : m (align8 a) = v) :
    a.toNat % 8 = 0 → ld32 C m a = some (lo32 v) := fun h => by
  rw [align8_lo h] at hd hv
  rw [ld32_lo C m a h, ite_eq_left hd, hv]

theorem ld32_zero {C : Ctx} {m : W → W} {a : W} (h4 : a.toNat % 4 = 0) (hd : C.dom (align8 a) = true) (hv : m (align8 a) = 0) :
    ld32 C m a = some 0 := by
  rw [ld32_eq C _ h4, ite_eq_left hd, hv]
  split <;> exact congrArg some (by decide)

theorem Reps.start {C : Ctx} (hD : DomL C) {m : W → W} (h : LvlStart C m) (z0 : m 86973087744 = 0) (z1 : m 86973087752 = 512)
    (z2 : m 91268055040 = 0) (z3 : m 91268055048 = 0) {name : Nat → Name} (hn : ∀ i j, name i = name j → i = j) (lit : Nat → Nat → Literal) :
    Reps C m (atoms0 name lit) := by
  have fr : ∀ t ∈ lvlTabs, Fresh' C m t := h.tabs
  have tLV : T64.Map64 C m nLV.d nLV.p 28 fun _ => 0 := fr nLV (by decide)
  have tLL : T8.Set8 C m nLL.d nLL.p 26 (fun _ => False) 0 := fr nLL (by decide)
  have tIN : T64.Map64 C m nINST.d nINST.p 26 fun _ => 0 := fr nINST (by decide)
  have tLI : T64.Map64 C m nLINST.d nLINST.p 26 fun _ => 0 := fr nLINST (by decide)
  have tLS : T64.Map64 C m nLSINST.d nLSINST.p 26 fun _ => 0 := fr nLSINST (by decide)
  have dm : ∀ a : W, 86973087744 ≤ a.toNat → a.toNat < 94489280512 → C.dom (align8 a) = true := fun a a1 a2 => by
    have := align8_toNat a; exact hD.lv _ (by omega) (by omega) (by omega)
  refine ⟨⟨h.lvn, Nat.zero_lt_one, (by decide : 1 ≤ 2 ^ 28), rfl, hn, fun _ => ⟨0, 0, 0, 2⟩, _, rfl, fun j hj => ?_, fun j j0 hj => ?_, tLV, fun j j0 hj => ?_,
    fun k hk => absurd rfl hk⟩, ⟨fun _ => ⟨false, [], 0⟩, 1, by decide, (by decide : 1 < 2 ^ 26), ?_, ?_⟩, ⟨_, tLI, fun k hk => absurd rfl hk⟩, ⟨_, tLS, fun k hk => absurd rfl hk⟩,
    ⟨_, tIN, fun k hk => absurd rfl hk, fun i i0 hi => absurd i0 (by have hi : i < 1 := hi; omega)⟩⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    refine ⟨?_, ?_, ?_, by decide, (by decide : (2 : W) &&& 1 = bitP .zero), by show (2 : W) &&& 2 = bitZ .zero; rw [show bitZ .zero = 2 from ite_eq_left (bitZ_iff.mpr fun _ => rfl)]; decide⟩
    · exact (ld32_zero (by decide) (dm _ (by decide) (by decide)) (by exact z0)).trans (by decide)
    · exact (ld32_zero (by decide) (dm _ (by decide) (by decide)) (by exact z0)).trans (by decide)
    · exact (ld32_val (v := 512) (dm _ (by decide) (by decide)) (by exact z1) (by decide)).trans (by decide)
  · exact absurd j0 (by have : j < 1 := hj; omega)
  · exact absurd j0 (by have : j < 1 := hj; omega)
  · have one : ∀ {j}, j < (atoms0 name lit).nls → j = 0 := fun {j} hj => Nat.lt_one_iff.mp hj
    refine ⟨h.lln, h.llp, Nat.zero_lt_one, ⟨Nat.le_refl _, by decide⟩, ⟨rfl, rfl⟩, fun j hj => ?_, fun j hj => ?_, fun j hj => by decide, fun j j0 hj => ?_, fun i j hi hj _ _ => ?_,
      fun i j hi hj _ => ?_, ?_⟩
    · obtain rfl := one hj
      refine ⟨?_, ?_, ?_, fun i x hx => ?_⟩
      · exact (ld32_zero (by decide) (dm _ (by decide) (by decide)) (by exact z2)).trans (by decide)
      · exact (ld32_zero (by decide) (dm _ (by decide) (by decide)) (by exact z2)).trans (by decide)
      · exact (ld32_zero (by decide) (dm _ (by decide) (by decide)) (by exact z3)).trans (by decide : some (0 : W) = some ((if false then 0 else bitL []) ||| bitN false <<< (8 : Nat)))
      · exact nomatch hx
    · exact .inl ⟨rfl, (fun _ q => nomatch q), rfl⟩
    · have := one hj; omega
    · rw [one hi, one hj]
    · rw [one hi, one hj]
    · obtain ⟨ib, b, nb, bits, slots, r1, r2, r3, r4⟩ := tLL
      exact ⟨ib, b, nb, bits, slots, r1, r2, r3, fun x => ⟨fun ⟨j, a, b, _⟩ => by have := one b; omega, fun q => ((r4 x).mpr q).elim⟩⟩
  · exact ⟨h.insn, Nat.zero_lt_one, (by decide : 1 ≤ 2 ^ 27), rfl, fun i i0 hi => by have hi : i < 1 := hi; omega⟩

/-- **`lvl_init` in zeroed memory** leaves the store of the start. -/
theorem lvl_init_reps {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} (hD : DomL C) (hv : Virgin s.mem 153545080832)
    (hz : ∀ a : W, 86973087744 ≤ a.toNat → a.toNat < 94489280512 → s.mem a = 0) {name : Nat → Name} (hn : ∀ i j, name i = name j → i = j)
    (lit : Nat → Nat → Literal) :
    wp (Nm.l_lvl_init C) (fun _ s' => SameF s.ffi s'.ffi ∧ Reps C s'.mem (atoms0 name lit) ∧ s'.mem GSS = 143881404416 ∧ Virgin s'.mem 172335562752 ∧
      ∀ a, ¬ LvlOwn a → s'.mem a = s.mem a) X s := by
  refine (lvl_init_wp hD.reg (hD.lv _ (by decide) (by decide) (by decide)) hv).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨h1, h2, h3, h4, h5⟩
  have hw : ∀ a : W, ¬ LvlOwn a → 86973087744 ≤ a.toNat → a.toNat < 94489280512 → s'.mem a = 0 := fun a a1 a2 a3 => (h4 a a1).trans (hz a a2 a3)
  exact ⟨h1, Reps.start hD h2 (hw _ (by unfold LvlOwn; decide) (by decide) (by decide)) (h5 (hz _ (by decide) (by decide)))
    (hw _ (by unfold LvlOwn; decide) (by decide) (by decide)) (hw _ (by unfold LvlOwn; decide) (by decide) (by decide)) hn lit, h2.ss, h3, h4⟩

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.lvl_init_reps
