import ConPanqueque.Prelude.OverStep

/-! # The override pass's name test

* `declP`: does the record at `ovX` declare the handle in `ovKey` (con-ron's `IDeclaration.names`: a value
  record's name, every member's name of a block)?  The answer is the flag `ovFL` (`declP_step`).
* `frame_cons`/`frame_get`: the locals a piece leaves alone. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem frame_cons {Γ Γ0 : Env} {mods : List MlS} (h : ∀ z, z ∉ mods → Γ.get z = Γ0.get z) (x : MlS)
    (hx : x ∈ mods) (v : BitVec 64) : ∀ z, z ∉ mods → T.Env.get ((x, v) :: Γ) z = Γ0.get z := by
  intro z hz
  have : z ≠ x := fun e => hz (e ▸ hx)
  rw [get_cons_ne _ _ _ _ this]; exact h z hz

theorem frame_get {Γ Γ0 : Env} {mods : List MlS} (h : ∀ z, z ∉ mods → Γ.get z = Γ0.get z) {x : MlS}
    (hx : x ∉ mods) {v : BitVec 64} (h0 : Γ0.get x = some v) : Γ.get x = some v := by rw [h x hx]; exact h0

theorem blkAt_len {H : List (BitVec 64)} {o : Nat} {xs : List (BitVec 64)} (h : BlkAt H o xs) :
    xs.length ≤ H.length := by
  cases e : xs.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    have := lt_of_get (h.2 n (by omega))
    omega

theorem boolW_inj {a b : Bool} (h : boolW a = boolW b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-! ## `declP` -/

def declBodyP : ProgHOL 64 :=
  .seq (.assign .local ovQX (.load .one (slotE ovQB ovQ 1)))
  (.seq (.assign .local ovQX (.load .one (offE ovQX 1)))
  (.seq (.ite (.cmp .equal (vv ovQX) (vv ovKey)) (.assign .local ovFL (.const 1)) .skip)
    (.assign .local ovQ (.op .add [vv ovQ, .const 1]))))

/-- `ovFL := 1` if the record at `ovX` declares `ovKey`, else `0`. -/
def declP : ProgHOL 64 :=
  .seq (.assign .local ovQX (.load .one (vv ovX)))
  (.ite (.cmp .equal (vv ovQX) (.const 4))
    (.seq (.assign .local ovQB (.load .one (offE ovX 2)))
    (.seq (.assign .local ovQN (.load .one (vv ovQB)))
    (.seq (.assign .local ovFL (.const 0))
    (.seq (.assign .local ovQ (.const 0))
      (.while (.cmp .lower (vv ovQ) (vv ovQN)) declBodyP)))))
    (.seq (.assign .local ovQX (.load .one (offE ovX 1)))
      (.assign .local ovFL (.cmp .equal (vv ovQX) (vv ovKey)))))

def declMods : List MlS := [ovQX, ovQB, ovQN, ovQ, ovFL]

theorem names_ind_contains (block : List IConstantInfo) (nP : Nat) (key : NIdx) :
    (IDeclaration.indDecl block nP).names.contains key = true ↔ ∃ i, ∃ hi : i < block.length, block[i].name = key := by
  simp only [IDeclaration.names, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨ci, hci, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hci
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, List.getElem_mem hi, rfl⟩

/-- **`declP`**: the flag says whether the record declares the key. -/
theorem declP_step {C : Ctx} {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F o : Nat} {d : IDeclaration} (hr : RecEnc C F C.H o d) (hX : Γ.get ovX = some (cellA C o))
    (key : NIdx) (hK : Γ.get ovKey = some (Enc.idxW key)) :
    Step (Inv (σ := σ) C s Γ [] D) declP (fun t => ∃ Γ', Γ'.get ovFL = some (if d.names.contains key then 1 else 0) ∧
      (∀ z, z ∉ declMods → Γ'.get z = Γ.get z) ∧ Inv C s Γ' [] D t) := by
  have hT := recEnc_tag hr
  refine step_seq (step_loadW ovQX (vv ovX) o _ hT (hD _ (by simp [ovVars])) (by simpa [sev, vv] using hX)) ?_
  have f0 : ∀ z, z ∉ declMods → T.Env.get ((ovQX, BitVec.ofNat 64 (tagOf d)) :: Γ) z = Γ.get z :=
    frame_cons (fun _ _ => rfl) ovQX (by simp [declMods]) _
  refine step_ifI _ _ (sev_eqC _ ovQX 4 (BitVec.ofNat 64 (tagOf d)) (by simp (config := {decide := true}) [T.Env.get_cons]))
    (fun h4 => ?_) (fun h4 => ?_)
  · have ht4 : tagOf d = 4 := tagOf_inj (tagOf_lt d) (by omega) (ite10_ne h4)
    cases d with
    | indDecl block nP =>
      obtain ⟨-, -, -, -, ob, hob, h3, h4', h59, -⟩ := hr
      obtain ⟨os, hlen, hblk, hcie, -⟩ := h4' C.H (fun _ _ _ h => h)
      refine step_seq (step_loadW ovQB (offE ovX 2) (o + 2) _ h3 (hD _ (by simp [ovVars]))
        (sev_off _ C ovX o 2 (frame_get f0 (by decide) hX))) ?_
      have f1 := frame_cons f0 ovQB (by simp [declMods]) (cellA C ob)
      refine step_seq (step_loadW ovQN (vv ovQB) ob _ hblk.1 (hD _ (by simp [ovVars]))
        (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
      have f2 := frame_cons f1 ovQN (by simp [declMods]) (BitVec.ofNat 64 (os.map (cellA C)).length)
      refine step_seq (step_assignI ovFL (.const 0) 0 (hD _ (by simp [ovVars])) rfl) ?_
      have f3 := frame_cons f2 ovFL (by simp [declMods]) 0
      refine step_seq (step_assignI ovQ (.const 0) 0 (hD _ (by simp [ovVars])) rfl) ?_
      have f4 := frame_cons f3 ovQ (by simp [declMods]) 0
      have hnl : os.length < 2 ^ 59 := by omega
      let P : Nat → Prop := fun i => ∃ i', ∃ hi' : i' < block.length, i' < i ∧ block[i'].name = key
      refine fun t ht => (step_whileCE (s := s) (D := D) _ _
        (fun C' Γ' => C' = C ∧ ∃ i, i ≤ os.length ∧ Γ'.get ovQ = some (BitVec.ofNat 64 i) ∧
          Γ'.get ovFL = some (if P i then 1 else 0) ∧ Γ'.get ovQN = some (BitVec.ofNat 64 os.length) ∧
          Γ'.get ovQB = some (cellA C ob) ∧ (∀ z, z ∉ declMods → Γ'.get z = Γ.get z))
        (fun C' Γ' => C' = C ∧ Γ'.get ovFL = some (if P os.length then 1 else 0) ∧
          (∀ z, z ∉ declMods → Γ'.get z = Γ.get z))
        C _ ⟨rfl, 0, Nat.zero_le _, by simp (config := {decide := true}) [T.Env.get_cons],
          by simp (config := {decide := true}) [T.Env.get_cons, P],
          by simp (config := {decide := true}) [T.Env.get_cons],
          by simp (config := {decide := true}) [T.Env.get_cons], f4⟩ ?_ t ht).imp id
        (fun ⟨hn, C', Γ', ⟨hC, gF, hag⟩, hq⟩ => by
          subst C'
          refine ⟨hn, Γ', ?_, hag, hq⟩
          rw [gF]
          have e : P os.length ↔ (IDeclaration.indDecl block nP).names.contains key = true := by
            rw [names_ind_contains]
            constructor
            · rintro ⟨i, hi, -, h⟩; exact ⟨i, hi, h⟩
            · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by omega, h⟩
          by_cases hp : P os.length
          · rw [ite_eq_left hp, ite_eq_left (e.mp hp)]
          · rw [ite_eq_right hp, ite_eq_right (fun h => hp (e.mpr h))])
      intro C' Γ' ⟨hC, i, hi, gQ, gF, gN, gB, hag⟩
      subst C'
      refine ⟨bw (i < os.length), sev_lowerV _ _ _ _ _ gQ gN (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
      · have : i = os.length := by have := bw_eq0' h0; omega
        subst this; exact ⟨rfl, gF, hag⟩
      · have hlt := bw_ne0' h1
        have hbi := hblk.2 i (by simpa using hlt)
        simp only [List.getElem_map] at hbi
        have hc := hcie i (by omega) hlt
        refine step_seq (step_loadW ovQX (slotE ovQB ovQ 1) _ _ hbi (hD _ (by simp [ovVars]))
          (by rw [sev_slot _ C ovQB ovQ ob i 1 gB gQ (by omega)])) ?_
        refine step_seq (step_loadW ovQX (offE ovQX 1) (os[i] + 1) _ hc.1.1 (hD _ (by simp [ovVars]))
          (sev_off _ C ovQX _ 1 (by simp (config := {decide := true}) [T.Env.get_cons]))) ?_
        let Γ2 : Env := (ovQX, Enc.idxW block[i].toConstantVal.name) :: (ovQX, cellA C os[i]) :: Γ'
        have gK2 : Γ2.get ovKey = some (Enc.idxW key) := by
          simp (config := {decide := true}) only [Γ2, T.Env.get_cons, ite_false]; rw [hag _ (by decide)]; exact hK
        have gF2 : Γ2.get ovFL = some (if P i then 1 else 0) := by
          simp (config := {decide := true}) only [Γ2, T.Env.get_cons, ite_false]; exact gF
        have branchT : block[i].name = key → (if P (i + 1) then (1 : BitVec 64) else 0) = 1 := fun en =>
          ite_eq_left ⟨i, by omega, by omega, en⟩
        have branchF : block[i].name ≠ key → (if P (i + 1) then (1 : BitVec 64) else 0) = (if P i then 1 else 0) := by
          intro ne
          have e : P (i + 1) ↔ P i := by
            constructor
            · rintro ⟨i', hi', h1, h2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
              · exact ⟨i', hi', h, h2⟩
              · exact absurd h2 ne
            · rintro ⟨i', hi', h1, h2⟩; exact ⟨i', hi', by omega, h2⟩
          by_cases hp : P i
          · rw [ite_eq_left (e.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (e.mp h)), ite_eq_right hp]
        refine step_seq (Q := fun t => ∃ Γ3, Γ3.get ovFL = some (if P (i + 1) then 1 else 0) ∧
            (∀ z, z ≠ ovFL → Γ3.get z = Γ2.get z) ∧ Inv C s Γ3 [] D t)
          (step_ifI _ _ (sev_eqv _ ovQX ovKey (Enc.idxW block[i].toConstantVal.name) (Enc.idxW key)
            (by simp (config := {decide := true}) [T.Env.get_cons]) gK2)
            (fun he => fun t ht => (step_assignI ovFL (.const 1) 1 (hD _ (by simp [ovVars])) rfl t ht).imp id
              (fun ⟨hn, hq⟩ => ⟨hn, _, by
                rw [branchT (by rw [name_cons_val]; exact Enc.idxW_inj (ite10_ne he))]
                simp (config := {decide := true}) [T.Env.get_cons], fun z hz => get_cons_ne _ _ _ _ hz, hq⟩))
            (fun he => fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, Γ2, by
                rw [branchF (fun e => ite10_eq he (by rw [← name_cons_val, e]))]; exact gF2,
                fun _ _ => rfl, hq⟩))) ?_
        · intro t ⟨Γ3, gF3, hag3, ht3⟩
          have gQ3 : Γ3.get ovQ = some (BitVec.ofNat 64 i) := by
            rw [hag3 _ (by decide)]; simp (config := {decide := true}) only [Γ2, T.Env.get_cons, ite_false]; exact gQ
          refine (step_assignI ovQ (.op .add [vv ovQ, .const 1]) _ (hD _ (by simp [ovVars])) (sev_succV _ ovQ i gQ3)
            t ht3).imp id (fun ⟨hn, hq⟩ => ⟨hn, C, _, ⟨rfl, i + 1, by omega, by simp (config := {decide := true}) [T.Env.get_cons],
              by rw [get_cons_ne _ _ _ _ (by decide)]; exact gF3, ?_, ?_, ?_⟩, hq⟩)
          · rw [get_cons_ne _ _ _ _ (by decide), hag3 _ (by decide)]
            simp (config := {decide := true}) only [Γ2, T.Env.get_cons, ite_false]; exact gN
          · rw [get_cons_ne _ _ _ _ (by decide), hag3 _ (by decide)]
            simp (config := {decide := true}) only [Γ2, T.Env.get_cons, ite_false]; exact gB
          · refine frame_cons (fun z hz => ?_) ovQ (by simp [declMods]) _
            rw [hag3 z (fun e => hz (by simp [e, declMods]))]
            have : z ≠ ovQX := fun e => hz (by simp [e, declMods])
            simp only [Γ2, get_cons_ne _ _ _ _ this]; exact hag z hz
    | _ => simp [tagOf] at ht4
  · have hv : isVal d = true := isVal_of_tag (fun e => ite10_eq h4 (by rw [e]))
    refine step_seq (step_loadW ovQX (offE ovX 1) (o + 1) _ (name_of_val hr hv) (hD _ (by simp [ovVars]))
      (sev_off _ C ovX o 1 (frame_get f0 (by decide) hX))) ?_
    refine fun t ht => (step_assignI ovFL (.cmp .equal (vv ovQX) (vv ovKey)) _ (hD _ (by simp [ovVars]))
      (sev_eqv _ ovQX ovKey (Enc.idxW (valName d)) (Enc.idxW key) (by simp (config := {decide := true}) [T.Env.get_cons])
        (by simp (config := {decide := true}) only [T.Env.get_cons, ite_false]; exact hK)) t ht).imp id
      (fun ⟨hn, hq⟩ => ⟨hn, _, ?_, frame_cons (frame_cons f0 ovQX (by simp [declMods]) _) ovFL (by simp [declMods]) _, hq⟩)
    rw [names_val hv]
    simp only [T.Env.get_cons, ite_true, List.contains_cons, List.contains_nil, Bool.or_false]
    by_cases e : valName d = key
    · subst e; simp
    · have : (key == valName d) = false := beq_eq_false_iff_ne.mpr (fun h => e h.symm)
      rw [this]; simp only [Bool.false_eq_true, ite_false]
      rw [ite_eq_right (fun h => e (Enc.idxW_inj h))]

/-! ## Word and list comparisons in frame form -/

/-! ## Stored constants -/

def tagCI : IConstantInfo → Nat
  | .axiomInfo .. => 0 | .defnInfo .. => 1 | .thmInfo .. => 2 | .indInfo .. => 3 | .ctorInfo .. => 4
  | .recInfo .. => 5

theorem cie_tag {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {ci : IConstantInfo} (h : CIE EB H o ci) :
    H[o]? = some (BitVec.ofNat 64 (tagCI ci)) := by
  cases ci <;> simp only [CIE] at h <;> simp only [tagCI] <;> first | exact h.2 | exact h.2.1

theorem rulesE_len {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {rs : List IRecRule}
    (hp : ∀ i (hi : i < rs.length), ∃ q, H[o + 1 + i]? = some (EB + BitVec.ofNat 64 (8 * q)) ∧ RuleE EB H q rs[i]) :
    rs.length ≤ H.length := by
  cases e : rs.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨q, hq, -⟩ := hp n (by omega)
    have := lt_of_get hq; omega

/-! ## Blocks -/

end ConPanqueque.Prelude
