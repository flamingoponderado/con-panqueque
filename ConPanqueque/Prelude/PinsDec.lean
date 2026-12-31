import ConPanqueque.Prelude.PinsI
import ConPanqueque.V.Enc

/-! # The program's decoding of the pin records

The program reads each pin record's role off its name node (`.str p x` with `p` the handle `0`) and its
level-parameter count (`pRole`), checks a `tc` record's type is a string literal node, and cuts the records
into pin sets by index scans (`skipI`, `skipNI`).  `decSetsI` is that decoding; `decSetsI_sound`: when it
succeeds, `decodePinsI` (the twin's) gives the same sets. -/

namespace ConPanqueque.Prelude

open ConLeche ConRon.Arena ConRon.Bridge

/-- A role code from a name's string and a level-parameter count: `tc`, `pin`, `proof` (none), `tpin` (one). -/
def roleOfStr (x : String) (n : Nat) : Nat :=
  if x = "tc" ∧ n = 0 then 1 else if x = "pin" ∧ n = 0 then 2 else if x = "proof" ∧ n = 0 then 3
  else if x = "tpin" ∧ n = 1 then 4 else 0

/-- The role the program reads off a record (`0`: none). -/
def pRole (st : EStore) : IDeclaration → Nat
  | .opaqueDecl cv _ =>
    match st.ns.view cv.name with
    | some (.str p x) => if ConPanqueque.V.Enc.idxW p = 0 then roleOfStr x cv.levelParams.length else 0
    | _ => 0
  | _ => 0

def tyOf : IDeclaration → EIdx
  | .opaqueDecl cv _ => cv.type
  | _ => default

def tpOf : IDeclaration → NIdx × EIdx
  | .opaqueDecl cv _ => (cv.levelParams.headD default, cv.type)
  | _ => (default, default)

/-- The first index from `j` whose record's role is not `r` (or the end). -/
def skipI (st : EStore) (ds : List IDeclaration) (r : Nat) (j : Nat) : Nat :=
  if h : j < ds.length then (if pRole st ds[j] = r then skipI st ds r (j + 1) else j) else j
termination_by ds.length - j

/-- The first index from `j` whose record is a `tc` (or the end). -/
def skipNI (st : EStore) (ds : List IDeclaration) (j : Nat) : Nat :=
  if h : j < ds.length then (if pRole st ds[j] = 1 then j else skipNI st ds (j + 1)) else j
termination_by ds.length - j

def rangeTy (ds : List IDeclaration) (a b : Nat) : List EIdx := ((ds.drop a).take (b - a)).map tyOf
def rangeTp (ds : List IDeclaration) (a b : Nat) : List (NIdx × EIdx) := ((ds.drop a).take (b - a)).map tpOf

/-- `n` operations from index `j`, ending exactly at `e`. -/
def decOpsE (st : EStore) (ds : List IDeclaration) (e : Nat) : Nat → Nat → Option (List PinOpI)
  | 0, j => if j = e then some [] else none
  | n + 1, j =>
    if h : j < ds.length then
      if pRole st ds[j] = 2 then
        (decOpsE st ds e n (skipI st ds 4 (skipI st ds 3 (j + 1)))).map fun os =>
          { pin := tyOf ds[j], proofs := rangeTy ds (j + 1) (skipI st ds 3 (j + 1)),
            typePins := rangeTp ds (skipI st ds 3 (j + 1)) (skipI st ds 4 (skipI st ds 3 (j + 1))) } :: os
      else none
    else none

/-- A string literal node's string. -/
def strLit (st : EStore) (ty : EIdx) : Option String :=
  match st.view ty with
  | some (.lit (.strVal s)) => some s
  | _ => none

theorem skipNI_ge (st : EStore) (ds : List IDeclaration) : ∀ j, j ≤ skipNI st ds j := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero => unfold skipNI; split <;> omega
  | succ k ih =>
    unfold skipNI
    split
    · split
      · omega
      · have := ih (j + 1) (by omega); omega
    · omega

theorem skipI_ge (st : EStore) (ds : List IDeclaration) (r : Nat) : ∀ j, j ≤ skipI st ds r j := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero => unfold skipI; split <;> omega
  | succ k ih =>
    unfold skipI
    split
    · split
      · have := ih (j + 1) (by omega); omega
      · omega
    · omega

/-- The pin sets from index `j`. -/
def decSetsI (st : EStore) (ds : List IDeclaration) (j : Nat) : Option (List INatOpPinSet) :=
  if h : j < ds.length then
    if pRole st ds[j] = 1 then
      match strLit st (tyOf ds[j]) with
      | some s =>
        (decOpsE st ds (skipNI st ds (j + 1)) 11 (j + 1)).bind fun os =>
          (PinAccI.finish { toolchain := s, ops := os }).bind fun p =>
            have : ds.length - skipNI st ds (j + 1) < ds.length - j := by
              have := skipNI_ge st ds (j + 1); omega
            (decSetsI st ds (skipNI st ds (j + 1))).map (p :: ·)
      | none => none
    else none
  else some []
termination_by ds.length - j

/-! ## Soundness -/

theorem roleOfStr_spec {x : String} {n r : Nat} (h : roleOfStr x n = r) (hr : r ≠ 0) :
    (r = 1 ∧ x = "tc" ∧ n = 0) ∨ (r = 2 ∧ x = "pin" ∧ n = 0) ∨ (r = 3 ∧ x = "proof" ∧ n = 0) ∨
      (r = 4 ∧ x = "tpin" ∧ n = 1) := by
  unfold roleOfStr at h
  by_cases h1 : x = "tc" ∧ n = 0
  · rw [ite_eq_left h1] at h; exact Or.inl ⟨h.symm, h1⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : x = "pin" ∧ n = 0
  · rw [ite_eq_left h2] at h; exact Or.inr (Or.inl ⟨h.symm, h2⟩)
  rw [ite_eq_right h2] at h
  by_cases h3 : x = "proof" ∧ n = 0
  · rw [ite_eq_left h3] at h; exact Or.inr (Or.inr (Or.inl ⟨h.symm, h3⟩))
  rw [ite_eq_right h3] at h
  by_cases h4 : x = "tpin" ∧ n = 1
  · rw [ite_eq_left h4] at h; exact Or.inr (Or.inr (Or.inr ⟨h.symm, h4⟩))
  rw [ite_eq_right h4] at h
  exact absurd h.symm hr

theorem idxW_eq0 {p : NIdx} (h : ConPanqueque.V.Enc.idxW p = 0) : p = default :=
  ConPanqueque.V.Enc.idxW_inj (by rw [h]; rfl)

theorem denoteN_str_view (ns : NStore) (h p : NIdx) (x : String) (hv : ns.view h = some (.str p x))
    (n : ConLeche.Name) (hn : denoteN ns h = some n) (q : ConLeche.Name) (hp : denoteN ns p = some q) :
    n = .str q x := by
  unfold denoteN at hn hp
  simp only [denoteNAux, hv, Option.bind_some, Option.map_eq_some_iff] at hn
  obtain ⟨q', hq', rfl⟩ := hn
  have := denoteNAux_mono ns _ _ p q' (Nat.le_succ _) hq'
  rw [hp] at this; cases this; rfl

/-- A record's role, read through the store. -/
theorem pRole_rel (st : EStore) (hA : denoteN st.ns default = some .anonymous) (d : IDeclaration)
    (hd : (Frontend.denoteDecl st d).isSome) (r : Nat) (hr : pRole st d = r) (h0 : r ≠ 0) :
    ∃ cv v, d = .opaqueDecl cv v ∧
      ((r = 1 ∧ pinRoleI st d = some ("tc", [], cv.type)) ∨ (r = 2 ∧ pinRoleI st d = some ("pin", [], cv.type)) ∨
        (r = 3 ∧ pinRoleI st d = some ("proof", [], cv.type)) ∨
        (r = 4 ∧ pinRoleI st d = some ("tpin", [cv.levelParams.headD default], cv.type))) := by
  cases d with
  | opaqueDecl cv v =>
    refine ⟨cv, v, rfl, ?_⟩
    simp only [pRole] at hr
    split at hr
    · rename_i p x hv
      split at hr
      · rename_i hp0
        have hpd := idxW_eq0 hp0; subst hpd
        obtain ⟨n, hn⟩ : ∃ n, denoteN st.ns cv.name = some n := by
          simp only [Frontend.denoteDecl] at hd
          split at hd
          · rename_i cv' x' hcv _
            simp only [Frontend.denoteCV] at hcv
            split at hcv
            · rename_i n' _ _ h1 _ _; exact ⟨n', h1⟩
            · cases hcv
          · simp at hd
        have hn' := denoteN_str_view st.ns cv.name default x hv n hn .anonymous hA
        subst hn'
        have hrole : pinRoleI st (.opaqueDecl cv v) = some (x, cv.levelParams, cv.type) := by
          simp [pinRoleI, hn]
        rcases roleOfStr_spec hr h0 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · left; refine ⟨e1, ?_⟩; rw [hrole, e2, List.length_eq_zero_iff.mp e3]
        · right; left; refine ⟨e1, ?_⟩; rw [hrole, e2, List.length_eq_zero_iff.mp e3]
        · right; right; left; refine ⟨e1, ?_⟩; rw [hrole, e2, List.length_eq_zero_iff.mp e3]
        · right; right; right; refine ⟨e1, ?_⟩; rw [hrole, e2]
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp e3
          rw [ha]; rfl
      · exact absurd hr.symm h0
    · exact absurd hr.symm h0
  | _ => simp [pRole] at hr; exact absurd hr.symm h0

theorem skipI_role (st : EStore) (ds : List IDeclaration) (r : Nat) :
    ∀ j k, j ≤ k → (hk : k < skipI st ds r j) → ∃ hl : k < ds.length, pRole st ds[k] = r := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero => intro k _ hk; unfold skipI at hk; split at hk <;> omega
  | succ n ih =>
    intro k hjk hk
    unfold skipI at hk
    split at hk
    · rename_i hj
      split at hk
      · rename_i hr
        rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
        · exact ⟨hj, hr⟩
        · exact ih (j + 1) (by omega) k (by omega) hk
      · omega
    · omega

theorem skipI_le (st : EStore) (ds : List IDeclaration) (r : Nat) :
    ∀ j, j ≤ ds.length → skipI st ds r j ≤ ds.length := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero => intro hj; unfold skipI; split <;> omega
  | succ n ih =>
    intro hj
    unfold skipI
    split
    · split
      · exact ih (j + 1) (by omega) (by omega)
      · omega
    · omega

theorem skipNI_le (st : EStore) (ds : List IDeclaration) :
    ∀ j, j ≤ ds.length → skipNI st ds j ≤ ds.length := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero => intro hj; unfold skipNI; split <;> omega
  | succ n ih =>
    intro hj
    unfold skipNI
    split
    · split
      · omega
      · exact ih (j + 1) (by omega) (by omega)
    · omega

theorem mapLast_append (a : PinAccI) (acc : List PinOpI) (o : PinOpI) (f : PinOpI → PinOpI)
    (h : a.ops = acc ++ [o]) : a.mapLast f = some { a with ops := acc ++ [f o] } := by
  unfold PinAccI.mapLast
  rw [h]; simp

/-- The proof records `[k, e)`. -/
theorem go_proofs (st : EStore) (ds : List IDeclaration) (hA : denoteN st.ns default = some .anonymous)
    (hden : ∀ d ∈ ds, (Frontend.denoteDecl st d).isSome) (done : List INatOpPinSet) (tc : String)
    (acc : List PinOpI) (e : Nat) (he : e ≤ ds.length) :
    ∀ k (o : PinOpI), k ≤ e → (∀ i, k ≤ i → (hi : i < e) → pRole st (ds[i]'(by omega)) = 3) →
      decodePinsGoI st done (some { toolchain := tc, ops := acc ++ [o] }) (ds.drop k) =
        decodePinsGoI st done (some { toolchain := tc, ops := acc ++ [{ o with proofs := o.proofs ++ rangeTy ds k e }] })
          (ds.drop e) := by
  intro k
  induction h : e - k generalizing k with
  | zero =>
    intro o hk _
    have : k = e := by omega
    subst this
    simp [rangeTy]
  | succ n ih =>
    intro o hk hall
    have hke : k < e := by omega
    have hkl : k < ds.length := by omega
    rw [List.drop_eq_getElem_cons hkl]
    obtain ⟨cv, v, hdk, hcase⟩ := pRole_rel st hA ds[k] (hden _ (List.getElem_mem hkl)) 3 (hall k (Nat.le_refl _) hke) (by decide)
    rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hrole⟩ | ⟨h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · simp only [decodePinsGoI, hrole, Option.bind_some]
      rw [mapLast_append _ acc o _ rfl]
      simp only [Option.bind_some]
      rw [ih (k + 1) (by omega) _ (by omega) (fun i hi1 hi2 => hall i (by omega) hi2)]
      congr 4
      simp only [rangeTy, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hkl, show e - k = (e - (k + 1)) + 1 by omega, List.take_succ_cons]
      simp [hdk, tyOf]
    · exact absurd h1 (by decide)

/-- The type-pin records `[k, e)`. -/
theorem go_tpins (st : EStore) (ds : List IDeclaration) (hA : denoteN st.ns default = some .anonymous)
    (hden : ∀ d ∈ ds, (Frontend.denoteDecl st d).isSome) (done : List INatOpPinSet) (tc : String)
    (acc : List PinOpI) (e : Nat) (he : e ≤ ds.length) :
    ∀ k (o : PinOpI), k ≤ e → (∀ i, k ≤ i → (hi : i < e) → pRole st (ds[i]'(by omega)) = 4) →
      decodePinsGoI st done (some { toolchain := tc, ops := acc ++ [o] }) (ds.drop k) =
        decodePinsGoI st done (some { toolchain := tc, ops := acc ++ [{ o with typePins := o.typePins ++ rangeTp ds k e }] })
          (ds.drop e) := by
  intro k
  induction h : e - k generalizing k with
  | zero =>
    intro o hk _
    have : k = e := by omega
    subst this
    simp [rangeTp]
  | succ n ih =>
    intro o hk hall
    have hke : k < e := by omega
    have hkl : k < ds.length := by omega
    rw [List.drop_eq_getElem_cons hkl]
    obtain ⟨cv, v, hdk, hcase⟩ := pRole_rel st hA ds[k] (hden _ (List.getElem_mem hkl)) 4 (hall k (Nat.le_refl _) hke) (by decide)
    rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hrole⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · simp only [decodePinsGoI, hrole, Option.bind_some]
      rw [mapLast_append _ acc o _ rfl]
      simp only [Option.bind_some]
      rw [ih (k + 1) (by omega) _ (by omega) (fun i hi1 hi2 => hall i (by omega) hi2)]
      congr 4
      simp only [rangeTp, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hkl, show e - k = (e - (k + 1)) + 1 by omega, List.take_succ_cons]
      simp [hdk, tpOf]

/-- `n` operations. -/
theorem go_ops (st : EStore) (ds : List IDeclaration) (hA : denoteN st.ns default = some .anonymous)
    (hden : ∀ d ∈ ds, (Frontend.denoteDecl st d).isSome) (done : List INatOpPinSet) (tc : String) (e : Nat) :
    ∀ n j (acc os : List PinOpI), decOpsE st ds e n j = some os →
      decodePinsGoI st done (some { toolchain := tc, ops := acc }) (ds.drop j) =
        decodePinsGoI st done (some { toolchain := tc, ops := acc ++ os }) (ds.drop e) ∧ os.length = n := by
  intro n
  induction n with
  | zero =>
    intro j acc os h
    simp only [decOpsE] at h
    split at h
    · rename_i hj; cases h; subst hj; simp
    · cases h
  | succ n ih =>
    intro j acc os h
    simp only [decOpsE] at h
    split at h
    · rename_i hj
      split at h
      · rename_i hr
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨os', hos', rfl⟩ := h
        have h1le : j + 1 ≤ skipI st ds 3 (j + 1) := skipI_ge st ds 3 (j + 1)
        have he1l : skipI st ds 3 (j + 1) ≤ ds.length := skipI_le st ds 3 (j + 1) (by omega)
        have hr3 := skipI_role st ds 3 (j + 1)
        generalize skipI st ds 3 (j + 1) = e1 at h1le he1l hr3 hos' ⊢
        have h2le : e1 ≤ skipI st ds 4 e1 := skipI_ge st ds 4 e1
        have he2l : skipI st ds 4 e1 ≤ ds.length := skipI_le st ds 4 e1 he1l
        have hr4 := skipI_role st ds 4 e1
        generalize skipI st ds 4 e1 = e2 at h2le he2l hr4 hos' ⊢
        obtain ⟨cv, v, hdj, hcase⟩ := pRole_rel st hA ds[j] (hden _ (List.getElem_mem hj)) 2 hr (by decide)
        rcases hcase with ⟨h1, _⟩ | ⟨_, hrole⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 (by decide)
        · rw [List.drop_eq_getElem_cons hj]
          simp only [decodePinsGoI, hrole, Option.bind_some]
          rw [go_proofs st ds hA hden done tc acc e1 he1l (j + 1) _ h1le (fun i hi1 hi2 => by
            obtain ⟨_, h⟩ := hr3 i hi1 hi2; exact h)]
          rw [go_tpins st ds hA hden done tc acc e2 he2l e1 _ h2le (fun i hi1 hi2 => by
            obtain ⟨_, h⟩ := hr4 i hi1 hi2; exact h)]
          obtain ⟨ih1, ih2⟩ := ih e2 _ os' hos'
          refine ⟨?_, by simp [ih2]⟩
          rw [ih1]
          simp [hdj, tyOf, List.append_assoc]
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
      · cases h
    · cases h

theorem strLit_tc (st : EStore) (ty : EIdx) (s : String) (h : strLit st ty = some s) : tcString st ty = some s := by
  unfold strLit at h
  split at h
  · rename_i s' hv
    cases h
    simp [tcString, denoteE, denoteEAux, hv]
  · cases h

/-- When the decoding succeeds, the twin's decoding gives the same sets. -/
theorem decSetsI_sound (st : EStore) (ds : List IDeclaration) (hA : denoteN st.ns default = some .anonymous)
    (hden : ∀ d ∈ ds, (Frontend.denoteDecl st d).isSome) :
    ∀ j ps, decSetsI st ds j = some ps → ∀ (done : List INatOpPinSet) (cur : Option PinAccI)
      (pOpt : List INatOpPinSet), ((cur = none ∧ pOpt = []) ∨ ∃ a p, cur = some a ∧ a.finish = some p ∧ pOpt = [p]) →
      decodePinsGoI st done cur (ds.drop j) = some (done ++ pOpt ++ ps) := by
  intro j
  induction h : ds.length - j using Nat.strongRecOn generalizing j with
  | _ n ih =>
    intro ps hps done cur pOpt hcur
    unfold decSetsI at hps
    split at hps
    · rename_i hj
      split at hps
      · rename_i hr
        split at hps
        · rename_i s hs
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hps
          obtain ⟨os, hos, p, hp, ps', hps', rfl⟩ := hps
          have hge := skipNI_ge st ds (j + 1)
          generalize skipNI st ds (j + 1) = e at hge hos hps'
          obtain ⟨cv, v, hdj, hcase⟩ := pRole_rel st hA ds[j] (hden _ (List.getElem_mem hj)) 1 hr (by decide)
          rcases hcase with ⟨_, hrole⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · have htc : tcString st cv.type = some s := by
              have := strLit_tc st _ s hs; rwa [hdj] at this
            obtain ⟨hgo, -⟩ := go_ops st ds hA hden (done ++ pOpt) s e 11 (j + 1) [] os hos
            rw [List.drop_eq_getElem_cons hj]
            have hstep : decodePinsGoI st done cur (ds[j] :: ds.drop (j + 1)) =
                decodePinsGoI st (done ++ pOpt) (some { toolchain := s }) (ds.drop (j + 1)) := by
              simp only [decodePinsGoI, hrole, htc, Option.bind_some]
              rcases hcur with ⟨rfl, rfl⟩ | ⟨a, p0, rfl, hf, rfl⟩
              · simp
              · simp [hf]
            rw [hstep, show ({ toolchain := s } : PinAccI) = { toolchain := s, ops := [] } from rfl, hgo]
            simp only [List.nil_append]
            have := ih (ds.length - e) (by omega) e rfl ps' hps' (done ++ pOpt) _ [p]
              (Or.inr ⟨_, p, rfl, hp, rfl⟩)
            rw [this]; simp
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
        · cases hps
      · cases hps
    · rename_i hj
      cases hps
      have hdrop : ds.drop j = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      rcases hcur with ⟨rfl, rfl⟩ | ⟨a, p0, rfl, hf, rfl⟩
      · simp [decodePinsGoI]
      · simp [decodePinsGoI, hf]

theorem decSetsI_decode (st : EStore) (ds : List IDeclaration) (hA : denoteN st.ns default = some .anonymous)
    (hden : ∀ d ∈ ds, (Frontend.denoteDecl st d).isSome) (ps : List INatOpPinSet) (h : decSetsI st ds 0 = some ps) :
    decodePinsI st ds = some ps := by
  have := decSetsI_sound st ds hA hden 0 ps h [] none [] (Or.inl ⟨rfl, rfl⟩)
  simpa [decodePinsI] using this

end ConPanqueque.Prelude
