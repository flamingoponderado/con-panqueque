import ConPanqueque.Prelude.HoistClos

/-! # The operations' grounds and the outer loop

* `seedP_step`: ground slot `g`'s first declaring record, when after `i` and unreached, is marked;
* `opsP_step`: at the record named `hz_nm`, every matching operation's grounds;
* `recordBody_step`: one record of the outer loop — `GI i` to `GI (i + 1)`;
* `outerP_step`: the outer loop — `GI 0` to `GI ℓ`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem pinWord {C : Ctx} {P : ConRon.Arena.Pins} (hb : ConPanqueque.Start.PinBlock C.EH P)
    (h52 : P.names.size = 52) (g : Nat) (hg : g < 52) : C.EH[64 + g]? = some (Enc.idxW P.names[g]!) := by
  rw [getElem!_pos P.names g (by omega)]; exact hb.names g (by omega)

theorem shl1_ofNat (i : Nat) (hi : 2 * i < 2 ^ 64) : BitVec.ofNat 64 i <<< (1 : Nat) = BitVec.ofNat 64 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i * 2 ^ 1 < 2 ^ 64)]
  omega

theorem sev_dbl (Γ : Env) (x : MlS) (i c : Nat) (hx : Γ.get x = some (BitVec.ofNat 64 i)) (hi : 2 * i + c < 2 ^ 64) :
    sev Γ (.op .add [.shift .lsl (vv x) (.const 1), .const (BitVec.ofNat 64 c)]) = some (BitVec.ofNat 64 (2 * i + c)) := by
  simp only [sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    show (1 : BitVec 64).toNat = 1 from rfl, show (1 : Nat) < 64 by decide, ite_true]
  rw [shl1_ofNat i (by omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

def seedMods : List MlS := [ovKey, hzV] ++ firstMods

theorem seedMods_fix : ∀ z ∈ hzFixed, z ∉ seedMods := by decide

/-- The operation at `i` and its pin slot. -/
def OpAt (P : Pins) (L : Array IDeclaration) (i o : Nat) : Prop :=
  ∃ cv v hh, L[i]! = .defnDecl cv v hh ∧ cv.name = P.names[o]!

/-- **One ground slot.** -/
theorem seedP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ)
    {i : Nat} (hi : i < ℓ) (hI : Γ.get hzI = some (BitVec.ofNat 64 i))
    (hP1 : Γ.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)))
    {o : Nat} {gs : List Nat} (hog : (o, gs) ∈ opTable) (hop : OpAt P L i o) {g : Nat} (hg : g ∈ gs)
    (hci : CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv) (hcl : ClosedX (EdgeW s.store L) ℓ i Tv (fun _ _ => False))
    (hle : CodeLe ℓ Tv) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (seedP g)
      (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv' ∧
        ClosedX (EdgeW s.store L) ℓ i Tv' (fun _ _ => False) ∧ CodeLe ℓ Tv' ∧ MonoT ℓ Tv Tv' ∧
        (∀ j, firstW L P.names[g]! = some j → i < j → Tv' j ≠ 0) ∧
        (∀ z, z ∉ seedMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hDo : ∀ x ∈ ovVars, x ∈ D := fun x hx => hD x (List.mem_append_left _ hx)
  have hℓ8 := hz.hℓ61
  have hg52 : g < 52 := (opTable_lt _ hog).2 g hg
  unfold seedP
  refine step_seq (ConPanqueque.Start.step_envLoadI (C := ctxH C0 H) ovKey _ (64 + g) _ (hDo _ (by simp [ovVars]))
    (by simp [sev]; exact (hz.hEB (64 + g)).symm) (pinWord hz.hb hz.h52 g hg52)) ?_
  refine step_cont (firstP_step (C := ctxH C0 H) hD (hz.drH hh) hz.hℓ hz.hcap
    (hzFix_ctxH (hzFix_cons hfix ovKey (by decide) _) H) P.names[g]!
    (by simp (config := {decide := true}) [T.Env.get_cons])) (fun t ⟨Γ2, gJ, hag2, ht2⟩ => ?_)
  refine step_here ?_ ht2
  have g2 : ∀ z, z ∉ seedMods → Γ2.get z = Γ.get z := fun z hz' => by
    rw [hag2 z (fun e => hz' (by simp [seedMods, e])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, seedMods]))]
  have hfx2 := hzFix_frame hfix g2 seedMods_fix
  have gI2 : Γ2.get hzI = some (BitVec.ofNat 64 i) := by rw [g2 _ (by decide)]; exact hI
  let j := (firstW L P.names[g]!).getD ℓ
  have hjl : j ≤ ℓ := by
    show (firstW L P.names[g]!).getD ℓ ≤ ℓ
    cases hf : firstW L P.names[g]! with
    | none => simp
    | some j' => have := (find_range_some hf).1; rw [hz.hℓ] at this; simp; omega
  have hjfirst : ∀ j', firstW L P.names[g]! = some j' → j' = j := fun j' hf => by
    show j' = (firstW L P.names[g]!).getD ℓ; rw [hf]; rfl
  -- untouched cases: the seed condition holds vacuously or already
  have keep : ∀ (hk : ∀ j', firstW L P.names[g]! = some j' → i < j' → Tv j' ≠ 0),
      Step (Inv (σ := σ) (ctxH C0 H) s Γ2 [] D) .skip
        (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv' ∧
          ClosedX (EdgeW s.store L) ℓ i Tv' (fun _ _ => False) ∧ CodeLe ℓ Tv' ∧ MonoT ℓ Tv Tv' ∧
          (∀ j, firstW L P.names[g]! = some j → i < j → Tv' j ≠ 0) ∧
          (∀ z, z ∉ seedMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) :=
    fun hk t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H, Tv, Γ2, hh, hci, hcl, hle, monoT_refl ℓ Tv, hk, g2, hq⟩)
  refine step_ifI _ _ (sev_lowerV _ _ _ i j gI2 gJ (by omega) (by omega)) (fun h1 => ?_) (fun h1 => ?_)
  · have hij : i < j := bw_ne0' h1
    refine step_ifI _ _ (sev_lowerV _ _ _ j ℓ gJ hfx2.n (by omega) (by omega)) (fun h2 => ?_) (fun h2 => ?_)
    · have hjl' : j < ℓ := bw_ne0' h2
      have hfj : firstW L P.names[g]! = some j := by
        cases hf : firstW L P.names[g]! with
        | none => exfalso; have : j = ℓ := by show (firstW L P.names[g]!).getD ℓ = ℓ; rw [hf]; rfl
                  omega
        | some j' => rw [hjfirst j' hf]
      have hseed : SeedW P.names L i j := ⟨o, gs, hog, hop, g, hg, hfj, hij⟩
      refine step_seq (readT_step (hDz _ (by simp [hzVars])) hh hfx2 hzJ hjl' hℓ8 gJ) ?_
      refine step_ifI _ _ (sev_eqC _ hzV 0 (BitVec.ofNat 64 (Tv j)) (by simp (config := {decide := true}) [T.Env.get_cons]))
        (fun h0 => ?_) (fun h0 => ?_)
      · have hT0 : Tv j = 0 := (bv_eq_iff (by have := hle j hjl'; omega) (by omega)).mp (ite10_ne h0)
        have gag : ∀ z, z ∉ seedMods → T.Env.get ((hzV, BitVec.ofNat 64 (Tv j)) :: Γ2) z = Γ.get z := fun z hz' => by
          rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, seedMods]))]; exact g2 z hz'
        refine fun t ht => (writeT_step hz.hok hh (hzFix_frame hfix gag seedMods_fix) hzJ hjl' hℓ8
          (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gJ) (vv hzP1) (2 * i + 1)
          (by simp only [sev, vv]; rw [gag _ (by decide)]; exact hP1) t ht).imp id
          (fun ⟨hn, hh2, hq⟩ => ⟨hn, _, _, _, hh2, ci_mark hci hjl' hT0 (.seed hseed), closed_mark hcl hT0,
            codeLe_upd hle (by omega), monoT_upd hT0, fun j' hf hij' => ?_, gag, hq⟩)
        rw [hjfirst j' hf]; simp [upd]
      · have hT0 : Tv j ≠ 0 := fun e => ite10_eq h0 (by rw [e])
        refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H, Tv, _, hh, hci, hcl, hle, monoT_refl ℓ Tv,
          fun j' hf hij' => by rw [hjfirst j' hf]; exact hT0,
          fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, seedMods]))]; exact g2 z hz', hq⟩)
    · have hjl' : ¬ j < ℓ := bw_eq0' h2
      exact keep (fun j' hf _ => by
        have := (find_range_some hf).1; rw [hz.hℓ] at this; rw [hjfirst j' hf] at this; exact absurd this hjl')
  · have hij : ¬ i < j := bw_eq0' h1
    exact keep (fun j' hf hij' => by rw [hjfirst j' hf] at hij'; exact absurd hij' hij)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The grounds of a matched operation, reached. -/
def GroundsIn (P : Pins) (L : Array IDeclaration) (i : Nat) (gs : List Nat) (Tv : Nat → Nat) : Prop :=
  ∀ g ∈ gs, ∀ j, firstW L P.names[g]! = some j → i < j → Tv j ≠ 0

theorem groundsIn_mono {P : Pins} {L : Array IDeclaration} {ℓ i : Nat} {gs : List Nat} {Tv Tv' : Nat → Nat}
    (hL : L.size = ℓ) (h : GroundsIn P L i gs Tv) (hm : MonoT ℓ Tv Tv') : GroundsIn P L i gs Tv' := by
  intro g hg j hf hij
  have hj : j < ℓ := by have := (find_range_some hf).1; rw [hL] at this; exact this
  rw [hm j hj (h g hg j hf hij)]; exact h g hg j hf hij

/-- The step's state. -/
structure SeedSt (P : Pins) (L : Array IDeclaration) (st : EStore) (ℓ i : Nat) (Tv : Nat → Nat) : Prop where
  ci : CI (SeedW P.names L) (EdgeW st L) ℓ i Tv
  cl : ClosedX (EdgeW st L) ℓ i Tv (fun _ _ => False)
  le : CodeLe ℓ Tv

theorem seedsP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {i : Nat} (hi : i < ℓ) {o : Nat} {gs : List Nat} (hog : (o, gs) ∈ opTable) (hop : OpAt P L i o) :
    ∀ (gs' : List Nat), (∀ g ∈ gs', g ∈ gs) → ∀ (Γ : Env) (Tv : Nat → Nat) (H : List (BitVec 64)),
      HzHeap C0.H r2 ℓ a Tv H → HzFix C0 r2 ℓ a Γ → Γ.get hzI = some (BitVec.ofNat 64 i) →
      Γ.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)) → SeedSt P L s.store ℓ i Tv →
      Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (seedsP gs')
        (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ SeedSt P L s.store ℓ i Tv' ∧ MonoT ℓ Tv Tv' ∧
          GroundsIn P L i gs' Tv' ∧ (∀ z, z ∉ seedMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t)
  | [], _, Γ, Tv, H, hh, _, _, _, hss => fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ =>
      ⟨hn, H, Tv, Γ, hh, hss, monoT_refl ℓ Tv, fun g hg => absurd hg (by simp), fun _ _ => rfl, hq⟩)
  | g :: gs', hsub, Γ, Tv, H, hh, hfix, hI, hP1, hss => by
    refine step_cont (seedP_step hz hD hh hfix hi hI hP1 hog hop (hsub g (List.mem_cons_self ..)) hss.ci hss.cl hss.le)
      (fun t ⟨H2, Tv2, Γ2, hh2, hci2, hcl2, hle2, hmo2, hg2, hag2, ht2⟩ => ?_)
    refine step_here ?_ ht2
    refine fun t ht => (seedsP_step hz hD hi hog hop gs' (fun g' hg' => hsub g' (List.mem_cons_of_mem _ hg')) Γ2 Tv2 H2
      hh2 (hzFix_frame hfix hag2 seedMods_fix) (by rw [hag2 _ (by decide)]; exact hI)
      (by rw [hag2 _ (by decide)]; exact hP1) ⟨hci2, hcl2, hle2⟩ t ht).imp id
      (fun ⟨hn, H3, Tv3, Γ3, hh3, hss3, hmo3, hg3, hag3, hq⟩ => ⟨hn, H3, Tv3, Γ3, hh3, hss3, monoT_trans hmo2 hmo3,
        fun g' hg' => by
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact fun j hf hij => by
              have hj : j < ℓ := by have := (find_range_some hf).1; rw [hz.hℓ] at this; exact this
              rw [hmo3 j hj (hg2 j hf hij)]; exact hg2 j hf hij
          · exact hg3 g' hg', fun z hz' => by rw [hag3 z hz']; exact hag2 z hz', hq⟩)

def opsMods : List MlS := [hzX, hzOp] ++ seedMods

theorem opsMods_fix : ∀ z ∈ hzFixed, z ∉ opsMods := by decide

/-- **The operations' grounds** at the record named `hz_nm`. -/
theorem opsP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {i : Nat} (hi : i < ℓ) {cv : IConstantVal} {v : EIdx} {hh' : ConLeche.ReducibilityHint}
    (hLi : L[i]! = .defnDecl cv v hh') :
    ∀ (tbl : List (Nat × List Nat)), (∀ og ∈ tbl, og ∈ opTable) → ∀ (Γ : Env) (Tv : Nat → Nat) (H : List (BitVec 64))
      (m0 : Bool), HzHeap C0.H r2 ℓ a Tv H → HzFix C0 r2 ℓ a Γ → Γ.get hzI = some (BitVec.ofNat 64 i) →
      Γ.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)) → Γ.get hzNm = some (Enc.idxW cv.name) →
      Γ.get hzOp = some (boolW m0) → SeedSt P L s.store ℓ i Tv →
      Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (opsP tbl)
        (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ SeedSt P L s.store ℓ i Tv' ∧ MonoT ℓ Tv Tv' ∧
          (∀ og ∈ tbl, cv.name = P.names[og.1]! → GroundsIn P L i og.2 Tv') ∧
          Γ'.get hzOp = some (boolW (m0 || tbl.any (fun og => cv.name == P.names[og.1]!))) ∧
          (tbl.any (fun og => cv.name == P.names[og.1]!) = false → Tv' = Tv) ∧
          (∀ z, z ∉ opsMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t)
  | [], _, Γ, Tv, H, m0, hh, _, _, _, _, hOp, hss => fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ =>
      ⟨hn, H, Tv, Γ, hh, hss, monoT_refl ℓ Tv, fun og h => absurd h (by simp), by simpa using hOp, fun _ => rfl,
        fun _ _ => rfl, hq⟩)
  | (o, gs) :: tbl, hsub, Γ, Tv, H, m0, hh, hfix, hI, hP1, hNm, hOp, hss => by
    have hDo : ∀ x ∈ ovVars, x ∈ D := fun x hx => hD x (List.mem_append_left _ hx)
    have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
    have hog := hsub _ (List.mem_cons_self ..)
    have ho52 := (opTable_lt _ hog).1
    refine step_seq (ConPanqueque.Start.step_envLoadI (C := ctxH C0 H) hzX _ (64 + o) _ (hDz _ (by simp [hzVars]))
      (by simp [sev]; exact (hz.hEB (64 + o)).symm) (pinWord hz.hb hz.h52 o ho52)) ?_
    let Γ1 : Env := (hzX, Enc.idxW P.names[o]!) :: Γ
    have g1 : ∀ z, z ∉ opsMods → Γ1.get z = Γ.get z := fun z hz' => by
      rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, opsMods]))]
    have hfx1 := hzFix_frame hfix g1 opsMods_fix
    refine step_seq (Q := fun t => ∃ H2 Tv2 Γ2, HzHeap C0.H r2 ℓ a Tv2 H2 ∧ SeedSt P L s.store ℓ i Tv2 ∧ MonoT ℓ Tv Tv2 ∧
        (cv.name = P.names[o]! → GroundsIn P L i gs Tv2) ∧
        Γ2.get hzOp = some (boolW (m0 || (cv.name == P.names[o]!))) ∧
        ((cv.name == P.names[o]!) = false → Tv2 = Tv) ∧
        (∀ z, z ∉ opsMods → Γ2.get z = Γ.get z) ∧ Inv (ctxH C0 H2) s Γ2 [] D t)
      (step_ifI _ _ (sev_eqv Γ1 hzNm hzX (Enc.idxW cv.name) (Enc.idxW P.names[o]!) (by rw [g1 _ (by decide)]; exact hNm)
        (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]))
        (fun he => ?_) (fun he => ?_)) ?_
    · -- the operation's record
      have hne : cv.name = P.names[o]! := Enc.idxW_inj (ite10_ne he)
      have hop : OpAt P L i o := ⟨cv, v, hh', hLi, hne⟩
      refine step_seq (seedsP_step hz hD hi hog hop gs (fun g hg => hg) Γ1 Tv H hh hfx1 (by rw [g1 _ (by decide)]; exact hI)
        (by rw [g1 _ (by decide)]; exact hP1) hss) ?_
      intro t ⟨H2, Tv2, Γ2, hh2, hss2, hmo2, hg2, hag2, ht2⟩
      refine (step_assignI hzOp (.const 1) (boolW true) (hDz _ (by simp [hzVars])) rfl t ht2).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, H2, Tv2, _, hh2, hss2, hmo2, fun _ => hg2, ?_, fun h => ?_, fun z hz' => ?_, hq⟩)
      · simp (config := {decide := true}) [T.Env.get_cons, hne]
      · simp [hne] at h
      · rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, opsMods])), hag2 z (fun e => hz' (by simp [opsMods, e]))]
        exact g1 z hz'
    · have hne : cv.name ≠ P.names[o]! := fun e => ite10_eq he (by rw [e])
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H, Tv, Γ1, hh, hss, monoT_refl ℓ Tv,
        fun h => absurd h hne, ?_, fun _ => rfl, g1, hq⟩)
      have hb : (cv.name == P.names[o]!) = false := beq_eq_false_iff_ne.mpr hne
      rw [get_cons_ne _ _ _ _ (by decide), hOp, hb, Bool.or_false]
    · intro t ⟨H2, Tv2, Γ2, hh2, hss2, hmo2, hg2, gOp2, hnm2, hag2, ht2⟩
      refine (opsP_step hz hD hi hLi tbl (fun og h => hsub og (List.mem_cons_of_mem _ h)) Γ2 Tv2 H2 _ hh2
        (hzFix_frame hfix hag2 opsMods_fix) (by rw [hag2 _ (by decide)]; exact hI) (by rw [hag2 _ (by decide)]; exact hP1)
        (by rw [hag2 _ (by decide)]; exact hNm) gOp2 hss2 t ht2).imp id
        (fun ⟨hn, H3, Tv3, Γ3, hh3, hss3, hmo3, hg3, gOp3, hnm3, hag3, hq⟩ => ⟨hn, H3, Tv3, Γ3, hh3, hss3,
          monoT_trans hmo2 hmo3, fun og hog' hmatch => ?_, ?_, fun h => ?_, fun z hz' => by rw [hag3 z hz']; exact hag2 z hz', hq⟩)
      · rcases List.mem_cons.mp hog' with rfl | hog'
        · exact groundsIn_mono hz.hℓ (hg2 hmatch) hmo3
        · exact hg3 og hog' hmatch
      · rw [gOp3]; simp only [List.any_cons, Bool.or_assoc]
      · simp only [List.any_cons, Bool.or_eq_false_iff] at h
        rw [hnm3 h.2, hnm2 h.1]

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def recordMods : List MlS := [hzD, hzTg, hzP1, hzP2, hzNm, hzI] ++ opsMods ++ scanMods

theorem recordMods_fix : ∀ z ∈ hzFixed, z ∉ recordMods := by decide

theorem edgeW_lt {st : EStore} {L : Array IDeclaration} {ℓ : Nat} (hL : L.size = ℓ) :
    ∀ k m, EdgeW st L k m → m < ℓ := fun _ _ ⟨_, _, hf, _⟩ => by
  have := (find_range_some hf).1; rw [hL] at this; exact this

/-- **One record of the outer loop.** -/
theorem recordBody_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ)
    {i : Nat} (hi : i < ℓ) (hI : Γ.get hzI = some (BitVec.ofNat 64 i))
    (hgi : GI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) recordBody
      (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ GI (SeedW P.names L) (EdgeW s.store L) ℓ (i + 1) Tv' ∧
        Γ'.get hzI = some (BitVec.ofNat 64 (i + 1)) ∧
        (∀ z, z ∉ recordMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hℓ8 := hz.hℓ61
  have hℓc := hz.hℓcap
  have hcap := hz.hcap
  unfold recordBody
  obtain ⟨oi, hoi0, hri⟩ := regAt hz.hdr i (by rw [hz.hℓ]; exact hi)
  rw [← getElem!_pos L i (by rw [hz.hℓ]; exact hi)] at hri
  have hoi : H[r2 + 1 + i]? = some (cellA C0 oi) := by rw [hh.kept _ (lt_of_get hoi0)]; exact hoi0
  have hriH := recEnc_keeps hri (keeps_of_kept hh.kept F)
  refine step_seq (step_loadW (C := ctxH C0 H) hzD (slotE kRB hzI 1) _ _ hoi (hDz _ (by simp [hzVars]))
    (by rw [sev_slot _ _ kRB hzI r2 i 1 hfix.rb hI (by omega)]; rfl)) ?_
  refine step_seq (step_loadW (C := ctxH C0 H) hzTg (vv hzD) oi _ (recEnc_tag hriH) (hDz _ (by simp [hzVars]))
    (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons]; rfl)) ?_
  refine step_seq (step_assignI hzP1 _ (BitVec.ofNat 64 (2 * i + 1)) (hDz _ (by simp [hzVars]))
    (sev_dbl _ hzI i 1 (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hI) (by omega))) ?_
  refine step_seq (step_assignI hzP2 _ (BitVec.ofNat 64 (2 * i + 2)) (hDz _ (by simp [hzVars]))
    (sev_dbl _ hzI i 2 (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hI) (by omega))) ?_
  let Γ1 : Env := (hzP2, BitVec.ofNat 64 (2 * i + 2)) :: (hzP1, BitVec.ofNat 64 (2 * i + 1)) ::
    (hzTg, BitVec.ofNat 64 (tagOf L[i]!)) :: (hzD, cellA C0 oi) :: Γ
  have g1 : ∀ z, z ∉ recordMods → Γ1.get z = Γ.get z := fun z hz' => by
    rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods])),
      get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods]))]
  have hfx1 := hzFix_frame hfix g1 recordMods_fix
  have gI1 : Γ1.get hzI = some (BitVec.ofNat 64 i) := by simp (config := {decide := true}) [Γ1, T.Env.get_cons, hI]
  -- the record's verdict, then the index
  refine step_seq (Q := fun t => ∃ H2 Tv2 Γ2, HzHeap C0.H r2 ℓ a Tv2 H2 ∧
      GI (SeedW P.names L) (EdgeW s.store L) ℓ (i + 1) Tv2 ∧ Γ2.get hzI = some (BitVec.ofNat 64 i) ∧
      (∀ z, z ∉ recordMods → Γ2.get z = Γ.get z) ∧ Inv (ctxH C0 H2) s Γ2 [] D t)
    (step_ifI _ _ (sev_eqC Γ1 hzTg 1 (BitVec.ofNat 64 (tagOf L[i]!)) (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]))
      (fun h1 => ?_) (fun h1 => ?_)) ?_
  · have ht1 : tagOf L[i]! = 1 := tagOf_inj (tagOf_lt _) (by omega) (ite10_ne h1)
    have hex : ∃ cv v hh', L[i]! = IDeclaration.defnDecl cv v hh' := by
      cases e : L[i]! with
      | defnDecl cv v hh' => exact ⟨cv, v, hh', rfl⟩
      | _ => rw [e] at ht1; simp [tagOf] at ht1
    obtain ⟨cv, v, hh', hdi⟩ := hex
    · have hname := name_of_val hriH (by rw [hdi]; rfl)
      rw [show valName L[i]! = cv.name by rw [hdi]; rfl] at hname
      refine step_seq (step_loadW (C := ctxH C0 H) hzNm (offE hzD 1) (oi + 1) _ hname (hDz _ (by simp [hzVars]))
        (sev_off _ _ hzD oi 1 (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]; rfl))) ?_
      refine step_seq (step_assignI hzOp (.const 0) (boolW false) (hDz _ (by simp [hzVars])) rfl) ?_
      let Γ2 : Env := (hzOp, boolW false) :: (hzNm, Enc.idxW cv.name) :: Γ1
      have g2 : ∀ z, z ∉ recordMods → Γ2.get z = Γ.get z := fun z hz' => by
        rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods, opsMods])),
          get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods]))]; exact g1 z hz'
      have hss0 : SeedSt P L s.store ℓ i Tv := ⟨ci_of_gi hgi, gi_closed hgi _, codeLe_gi (by omega) hgi⟩
      refine step_cont (opsP_step hz hD hi hdi opTable (fun og h => h) Γ2 Tv H false hh (hzFix_frame hfix g2 recordMods_fix)
        (by simp (config := {decide := true}) [Γ2, Γ1, T.Env.get_cons, hI])
        (by simp (config := {decide := true}) [Γ2, Γ1, T.Env.get_cons])
        (by simp (config := {decide := true}) [Γ2, T.Env.get_cons])
        (by simp (config := {decide := true}) [Γ2, T.Env.get_cons]) hss0)
        (fun t ⟨H3, Tv3, Γ3, hh3, hss3, hmo3, hgr3, gOp3, hnm3, hag3, ht3⟩ => ?_)
      refine step_here ?_ ht3
      have g3 : ∀ z, z ∉ recordMods → Γ3.get z = Γ.get z := fun z hz' => by
        rw [hag3 z (fun e => hz' (by simp [recordMods, e]))]; exact g2 z hz'
      -- the seeds of `i` are the matched operations' grounds
      have hseeds : ∀ j, SeedW P.names L i j → (opTable.any (fun og => cv.name == P.names[og.1]!)) = true ∧
          j < ℓ ∧ Tv3 j ≠ 0 := by
        intro j ⟨o, gs, hog, ⟨cv', v', hh2, hd2, hn2⟩, g, hg, hf, hij⟩
        rw [hdi] at hd2
        cases hd2
        refine ⟨List.any_eq_true.mpr ⟨(o, gs), hog, by simp [hn2]⟩, ?_, hgr3 (o, gs) hog hn2 g hg j hf hij⟩
        have := (find_range_some hf).1; rw [hz.hℓ] at this; exact this
      have gOp3' : Γ3.get hzOp = some (boolW (opTable.any (fun og => cv.name == P.names[og.1]!))) := by
        rw [gOp3]; simp
      refine step_ifI _ _ (sev_eqC _ hzOp 0 _ gOp3') (fun h0 => ?_) (fun h0 => ?_)
      · -- no operation: nothing reached
        have hnone : opTable.any (fun og => cv.name == P.names[og.1]!) = false := by
          cases e : opTable.any (fun og => cv.name == P.names[og.1]!)
          · rfl
          · rw [e] at h0; exact absurd (ite10_ne h0) (by decide)
        have hT3 := hnm3 hnone
        have hI3 : Γ3.get hzI = some (BitVec.ofNat 64 i) := by
          rw [hag3 _ (by decide)]; simp (config := {decide := true}) [Γ2, Γ1, T.Env.get_cons, hI]
        refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H3, Tv3, Γ3, hh3,
          by rw [hT3]; exact gi_noseed hgi (fun j hj => by have := (hseeds j hj).1; rw [hnone] at this; cases this),
          hI3, g3, hq⟩)
      · -- an operation: its closure
        have hP1' : Γ3.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)) := by
          rw [hag3 _ (by decide)]; simp (config := {decide := true}) [Γ2, Γ1, T.Env.get_cons]
        have hP2' : Γ3.get hzP2 = some (BitVec.ofNat 64 (2 * i + 2)) := by
          rw [hag3 _ (by decide)]; simp (config := {decide := true}) [Γ2, Γ1, T.Env.get_cons]
        have hI3 : Γ3.get hzI = some (BitVec.ofNat 64 i) := by
          rw [hag3 _ (by decide)]; simp (config := {decide := true}) [Γ2, Γ1, T.Env.get_cons, hI]
        refine fun t ht => (closureP_step hz hD hh3 (hzFix_frame hfix g3 recordMods_fix) hi hI3 hP1' hP2'
          ⟨hss3.ci, hss3.cl, hss3.le, fun j hj => ⟨(hseeds j hj).2.1, (hseeds j hj).2.2⟩⟩ t ht).imp id
          (fun ⟨hn, H4, Tv4, Γ4, hh4, hss4, hnp4, hag4, hq⟩ => ⟨hn, H4, Tv4, Γ4, hh4,
            ci_exit hss4.ci hss4.cl hss4.sd hnp4 (edgeW_lt hz.hℓ), by rw [hag4 _ (by decide), hI3],
            fun z hz' => by rw [hag4 z (fun e => hz' (by simp [recordMods, e]))]; exact g3 z hz', hq⟩)
  · -- not a definition: no operation
    have hn1 : tagOf L[i]! ≠ 1 := fun e => ite10_eq h1 (by rw [e])
    refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H, Tv, Γ1, hh,
      gi_noseed hgi (fun j ⟨o, gs, hog, ⟨cv', v', hh2, hd2, hn2⟩, _⟩ => by rw [hd2] at hn1; exact hn1 rfl),
      gI1, g1, hq⟩)
  · intro t ⟨H2, Tv2, Γ2, hh2, hgi2, gI2, hag2, ht2⟩
    refine (step_assignI hzI (.op .add [vv hzI, .const 1]) _ (hDz _ (by simp [hzVars])) (sev_succV _ hzI i gI2)
      t ht2).imp id (fun ⟨hn, hq⟩ => ⟨hn, H2, Tv2, _, hh2, hgi2, by simp (config := {decide := true}) [T.Env.get_cons],
        fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, recordMods]))]; exact hag2 z hz', hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- **The outer loop**: from no code to every record's first target. -/
theorem outerP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ)
    (hI : Γ.get hzI = some 0) (h0 : ∀ k, k < ℓ → Tv k = 0) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.while (.cmp .lower (vv hzI) (vv hzN)) recordBody)
      (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ (∀ k, k < ℓ → Tv' k = codeOf (tgtW s.store P.names L k)) ∧
        (∀ z, z ∉ recordMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  have hℓ8 := hz.hℓ61
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' Tv' i, C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧
      GI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv' ∧ i ≤ ℓ ∧ Γ'.get hzI = some (BitVec.ofNat 64 i) ∧
      (∀ z, z ∉ recordMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H' Tv', C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧
      GI (SeedW P.names L) (EdgeW s.store L) ℓ ℓ Tv' ∧ (∀ z, z ∉ recordMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) Γ ⟨H, Tv, 0, rfl, hh, fun k hk => by rw [h0 k hk, tgtOf_zero]; rfl, Nat.zero_le _,
      by rw [hI]; rfl, fun _ _ => rfl⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', Tv', hC, hh', hgi, hag⟩, hq⟩ => by
      subst hC
      refine ⟨hn, H', Tv', Γ', hh', fun k hk => ?_, hag, hq⟩
      rw [hgi k hk]; unfold tgtW; rw [hz.hℓ])
  intro C' Γ' ⟨H', Tv', i, hC, hh', hgi, hi, gI, hag⟩
  subst hC
  have hfx := hzFix_frame hfix hag recordMods_fix
  refine ⟨bw (i < ℓ), sev_lowerV _ _ _ _ _ gI hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : i = ℓ := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', Tv', rfl, hh', hgi, hag⟩
  · have hlt := bw_ne0' h1
    refine fun t ht => (recordBody_step hz hD hh' hfx hlt gI hgi t ht).imp id
      (fun ⟨hn, H2, Tv2, Γ2, hh2, hgi2, gI2, hag2, hq⟩ => ⟨hn, _, _, ⟨H2, Tv2, i + 1, rfl, hh2, hgi2, by omega, gI2,
        fun z hz' => by rw [hag2 z hz']; exact hag z hz'⟩, hq⟩)

end ConPanqueque.Prelude
