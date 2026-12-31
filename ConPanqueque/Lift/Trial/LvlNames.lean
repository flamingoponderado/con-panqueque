import ConPanqueque.Lift.Trial.LvlList

/-!
# Trial: the lists of names

`NmL`: list `p` of the store is the list of the names `ps`.  It stays while the lists do not move (`NmL.frame`) and when a list is added
(`NmL.move`).
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)


theorem LsRow.uniq {C : Ctx} {m : W → W} {a : Atoms} {j : Nat} {k k' : LsK} (h : LsRow C m a j k) (h' : LsRow C m a j k') (hj : j < 2 ^ 26)
    (hk : k.off + k.l.length ≤ 2 ^ 28) (hk' : k'.off + k'.l.length ≤ 2 ^ 28) : k = k' := by
  have e1 : k.off = k'.off := nw_inj (by omega) (by omega) (Option.some.inj (h.w0.symm.trans h'.w0))
  have e2 : k.l.length = k'.l.length := nw_inj (by omega) (by omega) (Option.some.inj (h.w4.symm.trans h'.w4))
  have e3 : k.nm = k'.nm := by
    have : ∀ b c : Bool, bitN b = bitN c → b = c := by decide
    exact this _ _ (Option.some.inj ((h.bytes hj).2.symm.trans (h'.bytes hj).2))
  have e4 : k.l = k'.l := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < k.l.length
    · have g1 := List.getElem?_eq_getElem hi
      have g2 := List.getElem?_eq_getElem (e2 ▸ hi)
      obtain ⟨a1, a2⟩ := h.el i _ g1
      obtain ⟨b1, b2⟩ := h'.el i _ g2
      rw [e1] at a1
      rw [g1, g2, nw_inj a2 b2 (Option.some.inj (a1.symm.trans b1))]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  cases k; cases k'; simp only at e1 e3 e4; rw [e1, e3, e4]

/-- List `p` is the list of the names `ps`. -/
def NmL (C : Ctx) (m : W → W) (a : Atoms) (p : Nat) (ps : List Name) : Prop :=
  p < a.nls ∧ ((p = 0 ∧ ps = []) ∨ (0 < p ∧ ∃ k : LsK, LsRow C m a p k ∧ k.off + k.l.length ≤ 2 ^ 28 ∧ k.nm = true ∧ (∀ x ∈ k.l, x < 2 ^ 28) ∧ ps = k.l.map a.name))

/-- A list of names stays while the lists do not move. -/
theorem NmL.frame {C : Ctx} {m m' : W → W} {a a' : Atoms} {p : Nat} {ps : List Name} (h : NmL C m a p ps) (h26 : a.nls < 2 ^ 26) (hx : a.Ext a')
    (e : ∀ q, LlOwn q → m' q = m q) : NmL C m' a' p ps := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.lt_of_lt_of_le h1 hx.nls, h2.imp id ?_⟩
  rintro ⟨p0, k, g1, g2, g3, g5, g4⟩
  refine ⟨p0, k, g1.frame (by omega) g2 (Nat.le_refl _) (hx.lvls p h1) fun b b1 b2 => ld32_congr b1 (e _ (.inr (.inr (.inl ?_)))), g2, g3, g5, by rw [hx.name]; exact g4⟩
  have := align8_toNat b
  omega

/-- A list of names stays when a list is added. -/
theorem NmL.move {C : Ctx} {m m' : W → W} {a a' : Atoms} {r r' : Nat → LsK} {P P' p : Nat} {ps : List Name} (h : NmL C m a p ps) (h26 : a.nls < 2 ^ 26)
    (l : Lists C m a r P) (l' : Lists C m' a' r' P') (hx : a.Ext a') (hr : ∀ j, j < a.nls → r' j = r j) : NmL C m' a' p ps := by
  obtain ⟨h1, h2⟩ := h
  have h1' := Nat.lt_of_lt_of_le h1 hx.nls
  refine ⟨h1', h2.imp id ?_⟩
  rintro ⟨p0, k, g1, g2, g3, g5, g4⟩
  obtain rfl : k = r p := g1.uniq (l.rows p h1) (by omega) g2 (Nat.le_trans (l.room p h1) l.cap.2)
  exact ⟨p0, r' p, l'.rows p h1', Nat.le_trans (l'.room p h1') l'.cap.2, by rw [hr p h1]; exact g3, by rw [hr p h1]; exact g5, by rw [hr p h1, hx.name]; exact g4⟩

/-- The length of a list, of names or of levels. -/
theorem Lists.len {C : Ctx} {m : W → W} {a : Atoms} {r : Nat → LsK} {P j : Nat} (h : Lists C m a r P) (hj : j < a.nls) :
    ld32 C m (LLA j + 4) = some (nw (a.lvls j).length) ∧ (a.lvls j).length < 2 ^ 32 := by
  have e : (a.lvls j).length = (r j).l.length := by
    rcases h.den j hj with ⟨-, -, e⟩ | ⟨-, _, -, -, e⟩
    · rw [e, List.length_map]
    · rw [e, List.length_replicate]
  have := h.room j hj
  have := h.cap
  rw [e]
  exact ⟨(h.rows j hj).w4, by omega⟩


end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.NmL.move
