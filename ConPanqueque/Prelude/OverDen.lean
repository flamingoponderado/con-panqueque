import ConPanqueque.Prelude.Defs
import ConPanqueque.Prelude.Prep

/-! # The override pass's facts, at con-leche's records

`frontW_denote`: the front and the rest the pass builds on handles (`frontW`) denote con-leche's
`frontSpec` of the records, given every prelude record has a key (`KeyW`).  The name tests transport by
`declares_denote` (`denoteN` is injective in a well-formed store). -/

open ConRon.Arena ConRon.Bridge ConRon.Bridge.Frontend

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

theorem denoteDecls_len {st : EStore} : ∀ {l : List IDeclaration} {lP : List Declaration},
    denoteDecls st l = some lP → lP.length = l.length
  | [], lP, h => by simp [denoteDecls] at h; subst h; rfl
  | d :: ds, lP, h => by
    simp only [denoteDecls] at h
    split at h
    · rename_i x xs _ hxs
      simp only [Option.some.injEq] at h; subst h
      simp [denoteDecls_len hxs]
    · cases h

theorem denoteDecls_get {st : EStore} : ∀ {l : List IDeclaration} {lP : List Declaration},
    denoteDecls st l = some lP → ∀ i (hi : i < l.length) (hi' : i < lP.length),
      ConRon.Arena.Frontend.denoteDecl st l[i] = some lP[i]
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | d :: ds, lP, h, i, hi, hi' => by
    simp only [denoteDecls] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h; subst h
      cases i with
      | zero => exact hx
      | succ i => exact denoteDecls_get hxs i (by simpa using hi) (by simpa using hi')
    · cases h

theorem keyOf_denote {st : EStore} {p : IDeclaration} {pP : Declaration}
    (hp : ConRon.Arena.Frontend.denoteDecl st p = some pP) (hk : p.names.head? = some (keyOf p)) :
    denoteN st.ns (keyOf p) = some (preludeKey pP) := by
  have hn := declNames_denote hp
  cases e : p.names with
  | nil => rw [e] at hk; cases hk
  | cons n ns =>
    rw [e] at hk hn
    simp only [List.head?_cons, Option.some.injEq] at hk
    simp only [ConRon.Arena.Frontend.denoteNList] at hn
    cases hd : denoteN st.ns n with
    | none => rw [hd] at hn; simp at hn
    | some nP =>
      cases hds : ConRon.Arena.Frontend.denoteNList st.ns ns with
      | none => rw [hd, hds] at hn; simp at hn
      | some nsP =>
        rw [hd, hds] at hn
        simp only [Option.some.injEq] at hn
        rw [← hk, hd, preludeKey, ← hn]; rfl

theorem declW_denote {st : EStore} (hwf : StoreWF st) {k : NIdx} {n : Name} (hk : denoteN st.ns k = some n)
    {d : IDeclaration} {dP : Declaration} (hd : ConRon.Arena.Frontend.denoteDecl st d = some dP) :
    declW k d = declares n dP := by
  rw [← declares_denote hwf hk hd, ConRon.Arena.Frontend.declares, declW]

/-- `pickW` denotes con-leche's `pickSpec`. -/
theorem pickW_denote {st : EStore} (hwf : StoreWF st) {k : NIdx} {n : Name} (hk : denoteN st.ns k = some n)
    (p : IDeclaration) (pP : Declaration) (hp : ConRon.Arena.Frontend.denoteDecl st p = some pP) :
    ∀ (Q : List IDeclaration) (QP : List Declaration), denoteDecls st Q = some QP →
      ConRon.Arena.Frontend.denoteDecl st ((pickW k Q).1.getD p) = some ((pickSpec n QP).1.getD pP) ∧
      denoteDecls st (pickW k Q).2 = some (pickSpec n QP).2
  | [], QP, h => by
    simp only [denoteDecls, Option.some.injEq] at h; subst h
    simp [pickW, pickSpec, hp, denoteDecls]
  | d :: ds, QP, h => by
    simp only [denoteDecls] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h; subst h
      have hdec := declW_denote hwf hk hx
      obtain ⟨ih1, ih2⟩ := pickW_denote hwf hk p pP hp ds xs hxs
      cases hd : declW k d
      · have hd' : declares n x = false := by rw [← hdec, hd]
        rcases ep : pickSpec n xs with ⟨m, r⟩
        rw [ep] at ih1 ih2
        simp only [pickW, pickSpec, hd, hd', Bool.false_eq_true, ite_false, ep]
        refine ⟨ih1, ?_⟩
        simp only [denoteDecls, hx, ih2]
      · have hd' : declares n x = true := by rw [← hdec, hd]
        simp only [pickW, pickSpec, hd, hd', ite_true, Option.getD_some]
        exact ⟨hx, hxs⟩
    · cases h

/-- **`frontW` denotes con-leche's `frontSpec`.** -/
theorem frontW_denote {st : EStore} (hwf : StoreWF st) : ∀ (P : List IDeclaration) (PP : List Declaration)
    (Q : List IDeclaration) (QP : List Declaration), KeyW P → denoteDecls st P = some PP →
    denoteDecls st Q = some QP →
      denoteDecls st (frontW P Q).1 = some (frontSpec PP QP).1 ∧
      denoteDecls st (frontW P Q).2 = some (frontSpec PP QP).2
  | [], PP, Q, QP, _, hP, hQ => by
    simp only [denoteDecls, Option.some.injEq] at hP; subst hP
    simp [frontW, frontSpec, hQ, denoteDecls]
  | p :: ps, PP, Q, QP, hK, hP, hQ => by
    simp only [denoteDecls] at hP
    split at hP
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at hP; subst hP
      have hk := keyOf_denote hx (hK p (List.mem_cons_self ..))
      obtain ⟨e1, e2⟩ := pickW_denote hwf hk p x hx Q QP hQ
      obtain ⟨f1, f2⟩ := frontW_denote hwf ps xs _ _ (fun q hq => hK q (List.mem_cons_of_mem _ hq)) hxs e2
      rcases ep : pickSpec (preludeKey x) QP with ⟨m, r⟩
      rw [ep] at e1 f1 f2
      rcases ef : frontSpec xs r with ⟨f, rest⟩
      rw [ef] at f1 f2
      simp only [frontW, frontSpec, ep, ef]
      refine ⟨?_, f2⟩
      simp only [denoteDecls, e1, f1]
    · cases hP

