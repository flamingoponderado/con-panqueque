import ConPanqueque.Lift.Checker.Rk3Hand
import ConPanqueque.Lift.Checker.Rk3Ib

/-!
# the second reading of any ordinary record

`Odd3` names the records that need more: a definition or opaque constant with a gate, `Quot.sound`, the quotient's constants and the blocks.  **`rec3_any`**: every other record is checked by its second reading.  **`runall_any`**: the loop of the last phase, with the odd records as its only hypothesis about a record.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Rec2 Ty2 Snap)
open ConLeche (SetTheory)

universe w

variable {σ : Type}

/-- **The records that need more**: a gated name, `Quot.sound`, the quotient's constants, a block. -/
def Odd3 (D : Declaration) (d : DeclRec) : Prop :=
  GateD D ∨ (∃ c, D = .axiomDecl c ∧ c.name = quotSoundName) ∨ (∃ cv y, d = .quot cv y) ∨ ∃ tys cts rcs, d = .ind tys cts rcs

/-- An unsafe axiom is no declaration. -/
theorem declOf_axu {st : StateD} {cv : CVRec} {D : Declaration} (h : declOf st.lk (.ax cv true) = .ok (.inl D)) : False := by
  have h : declOfF st.name st.level st.expr (.ax cv true) = .ok (.inl D) := h
  unfold declOfF at h; (try dsimp only at h)
  cases e : cvOfF st.name st.level st.expr cv with
  | error x => rw [e] at h; cases h
  | ok c => rw [e] at h; exact nomatch Except.ok.inj h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration}
  {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {pins : List NatOpPinSet}

/-- **The second reading of a record that is not odd.** -/
theorem rec3_any {V : Type w} [SetTheory V] {Q : W → St σ → Prop} (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) {kd : W} (hS : s.mem 68719484768 ≠ 0 → StoOk env D)
    (hOt : ∀ {e s d e' s' L}, NM.L2.Oth2 V e s d e' s' L → Qr e s d e' s' L) (hO : Odd3 D d → wp (Nm.l_fe_rread C (nw a) kd) Q X s)
    (hQ : ∀ s' env' g', StpM V (RecS R.cmp) Qr (TyS R.cmp) pins (s.mem 68719484768 = 0) env g D env' g' → Iv3 R env' g' s' → SameF s.ffi s'.ffi →
      (∀ q, Kp3 q → s'.mem q = s.mem q) → Q (nw a + nw (l.length + 1)) s') : wp (Nm.l_fe_rread C (nw a) kd) Q X s := by
  by_cases o : Odd3 D d
  · exact hO o
  have ni : ∀ tys cts rcs, d ≠ .ind tys cts rcs := fun tys cts rcs e => o (.inr (.inr (.inr ⟨tys, cts, rcs, e⟩)))
  have nq : ∀ cv y, d ≠ .quot cv y := fun cv y e => o (.inr (.inr (.inl ⟨cv, y, e⟩)))
  have hI : kd = 6 → wp (Nm.l_fe_r_ind C (nw a)) Q X s.dec := fun _ => Rw3.no_ind (s := s.dec) hw h0 ni
  by_cases ha : ∃ cv u, d = .ax cv u
  · obtain ⟨cv, u, rfl⟩ := ha
    cases u with
    | true => exact (declOf_axu hw.dc).elim
    | false => exact rec3_ax h hw h0 rfl (fun c e x => o (.inr (.inl ⟨c, e, x⟩))) hI fun s' env' g' a => hQ s' env' g' a.m
  · exact rec3_val h hw h0 hS (fun x => o (.inl x)) hOt hI (fun cv u e => ha ⟨cv, u, e⟩) nq hQ

/-- **The last phase**, but for the odd records. -/
theorem runall_any {V : Type w} [SetTheory V] {ans : W → BitVec 8} {ord : Nat → Declaration} {T : Nat → RowD} {nb n : Nat} {Q : W → St σ → Prop} {Dx : List Declaration} (hOt : ∀ {e s d e' s' L}, NM.L2.Oth2 V e s d e' s' L → Qr e s d e' s' L) (hK : NM.L2.RelsOk V (RecS R.cmp) Qr (TyS R.cmp)) (hg : NM.L2.Inv g) (hg0 : g.c = {})
    (h : Iv3 R Env.empty g s) (hnn : (s.mem 68719483144).toNat ≤ 268435456) (hI : RowsI R T nb n 314606354432 Dx s.mem) (hM : (s.mem 68719478424).toNat ≤ 33554432)
    {N : W} (h1 : AnsOk ans N s.ffi (nm [99, 108, 97, 105, 109])) {PA PS : W → W → Prop} (hag : TwoOk PA s.ffi (nm [97, 103, 114, 101, 101])) (hsp : TwoOk PS s.ffi (nm [115, 112, 97, 119, 110]))
    (ho : ∀ i w, i < (s.mem 68719478424).toNat → ld32 C s.mem (311921999872 + nw i <<< (2 : Nat)) = some w → (T w.toNat).D = ord i)
    (hsk : Ann C PA PS s.mem nb n → ∀ i, i < (s.mem 68719478424).toNat → s.mem 68719478424 = N → ans (nw i) = 0 → NM.L2.AllG V (Pfx ord i) → NM.L2.GoodAt V (Pfx ord i) (ord i))
    (hO : ∀ r, r < n → ∀ e1 g1 s1 kd, MdAt V e1 g1 → Iv3 R e1 g1 s1 → Rw3 R s1.mem r (T r).D (T r).a (T r).k (T r).l (T r).d (T r).st → P3 s1.mem (T r).k ((T r).k + (dcEs (T r).d).length) → (∃ fl, ld32 C s1.mem (rkrA r + 28) = some fl ∧ kd = fl &&& 255) →
      Odd3 (T r).D (T r).d → (s1.mem 68719484768 ≠ 0 → StoOk e1 (T r).D) →
      wp (Nm.l_fe_rread C (nw (T r).a) kd) (fun _ s2 => ∃ env' g', StpM V (RecS R.cmp) Qr (TyS R.cmp) pins (s1.mem 68719484768 = 0) e1 g1 (T r).D env' g' ∧ Iv3 R env' g' s2 ∧
        SameF s1.ffi s2.ffi ∧ ∀ q, Kp3 q → s2.mem q = s1.mem q) X s1)
    (hQ : Ann C PA PS s.mem nb n → ∀ s' i, i ≤ (s.mem 68719478424).toNat → (i = 0 ∨ s.mem 68719478424 = N) → (∀ k, k < i → ans (nw k) ≠ 2) → (i = (s.mem 68719478424).toNat ∨ (s.mem 68719478424 = N ∧ ans (nw i) = 2)) → NM.L2.AllG V (Pfx ord i) → (i = (s.mem 68719478424).toNat → ∀ r, nb ≤ r → r < n → (T r).D ∈ Pfx ord i) → Q 0 s') :
    wp (Nm.l_rk_run_all C) Q X s :=
  runall_wp hK hg hg0 h hnn hI hM h1 hag hsp ho hsk (fun r hr Dy e1 g1 s1 kd i0 iG iS i1 i2 i3 i5 => rec3_any i1 i2 i3 (fun c => i0.sto hK hg hg0 iG (iS c)) hOt
    (fun o => (hO r hr e1 g1 s1 kd (i0.mdl hK hg hg0 iG) i1 i2 i3 i5 o fun c => i0.sto hK hg hg0 iG (iS c))) fun s' env' g' a1 a2 a3 a4 => ⟨env', g', a1, a2, a3, a4⟩) hQ

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rec3_any
#print axioms ConPanqueque.Lift.Front.runall_any
