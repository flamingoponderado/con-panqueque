import ConPanqueque.Prelude.HoistProg

/-! # The hoist pass's fixed locals, its heap, and `firstP`

* `HzFix`: the locals every piece keeps (`kRB`, `hz_n`, `hz_a`, `hz_cb`);
* `HzHeap`: the heap during the pass — the cells before the pass kept, the codes `Tv` at `hz_a`, the
  registry's slots copied at `hz_cb`;
* `firstP_step`: `hz_j` is `firstW L key`, or `ℓ`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The locals the pass keeps. -/
structure HzFix (C : Ctx) (r2 ℓ a : Nat) (Γ : Env) : Prop where
  rb : Γ.get kRB = some (cellA C r2)
  n : Γ.get hzN = some (BitVec.ofNat 64 ℓ)
  ta : Γ.get hzA = some (cellA C a)
  cb : Γ.get hzCb = some (cellA C (a + ℓ))

def hzFixed : List MlS := [kRB, hzN, hzA, hzCb]

theorem hzFix_frame {C : Ctx} {r2 ℓ a : Nat} {Γ Γ' : Env} {mods : List MlS} (h : HzFix C r2 ℓ a Γ)
    (hf : ∀ z, z ∉ mods → Γ'.get z = Γ.get z) (hm : ∀ z ∈ hzFixed, z ∉ mods) : HzFix C r2 ℓ a Γ' :=
  ⟨by rw [hf _ (hm _ (by simp [hzFixed]))]; exact h.rb, by rw [hf _ (hm _ (by simp [hzFixed]))]; exact h.n,
    by rw [hf _ (hm _ (by simp [hzFixed]))]; exact h.ta, by rw [hf _ (hm _ (by simp [hzFixed]))]; exact h.cb⟩

theorem hzFix_cons {C : Ctx} {r2 ℓ a : Nat} {Γ : Env} (h : HzFix C r2 ℓ a Γ) (x : MlS) (hx : x ∉ hzFixed)
    (v : BitVec 64) : HzFix C r2 ℓ a ((x, v) :: Γ) :=
  hzFix_frame h (mods := [x]) (fun z hz => get_cons_ne _ _ _ _ (fun e => hz (by simp [e])))
    (fun z hz e => hx (by simp at e; subst e; exact hz))

/-- The heap during the pass. -/
structure HzHeap (H0 : List (BitVec 64)) (r2 ℓ a : Nat) (Tv : Nat → Nat) (H : List (BitVec 64)) : Prop where
  kept : ∀ c, c < H0.length → H[c]? = H0[c]?
  base : H0.length ≤ a
  len : a + 2 * ℓ ≤ H.length
  t : ∀ k, k < ℓ → H[a + k]? = some (BitVec.ofNat 64 (Tv k))
  cp : ∀ k, k < ℓ → H[a + ℓ + k]? = H0[r2 + 1 + k]?

theorem hzHeap_prefix {H0 : List (BitVec 64)} {r2 ℓ a : Nat} {Tv : Nat → Nat} {H H' : List (BitVec 64)}
    (h : HzHeap H0 r2 ℓ a Tv H) (hp : H <+: H') : HzHeap H0 r2 ℓ a Tv H' := by
  obtain ⟨r, rfl⟩ := hp
  have hl := h.len
  refine ⟨fun c hc => ?_, h.base, by simp; omega, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem?_append_left (by have := h.base; omega)]; exact h.kept c hc
  · rw [List.getElem?_append_left (by omega)]; exact h.t k hk
  · rw [List.getElem?_append_left (by omega)]; exact h.cp k hk

/-- A code written. -/
theorem hzHeap_setT {H0 : List (BitVec 64)} {r2 ℓ a : Nat} {Tv : Nat → Nat} {H : List (BitVec 64)}
    (h : HzHeap H0 r2 ℓ a Tv H) {k : Nat} (hk : k < ℓ) (v : Nat) :
    HzHeap H0 r2 ℓ a (fun j => if j = k then v else Tv j) (H.set (a + k) (BitVec.ofNat 64 v)) := by
  have hl := h.len
  have hb := h.base
  refine ⟨fun c hc => ?_, hb, by simp; omega, fun j hj => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact h.kept c hc
  · by_cases e : j = k
    · subst e; simp only [ite_true]; rw [List.getElem?_set_self (by omega)]
    · simp only [e, ite_false]; rw [List.getElem?_set_ne (by omega)]; exact h.t j hj
  · rw [List.getElem?_set_ne (by omega)]; exact h.cp j hj

theorem keeps_of_kept {H0 H : List (BitVec 64)} (hk : ∀ c, c < H0.length → H[c]? = H0[c]?) (F : Nat) :
    KeepsAbove F H0 H := fun c _ v hv => by
  have hc : c < H0.length := lt_of_get hv
  rw [hk c hc]; exact hv

/-- The registry, read in the pass's heap. -/
theorem declsRel_kept {C : Ctx} {F r2 capD : Nat} {L : Array IDeclaration} {H : List (BitVec 64)}
    (hdr : DeclsRel C F r2 capD C.H L) (hk : ∀ c, c < C.H.length → H[c]? = C.H[c]?) (hl : C.H.length ≤ H.length) :
    DeclsRel (ctxH C H) F r2 capD H L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdr
  refine ⟨by rw [hk _ (lt_of_get h1)]; exact h1, h2, h3, by omega, fun k hk' => ?_⟩
  obtain ⟨o, ho, hr⟩ := h5 k hk'
  exact ⟨o, by rw [hk _ (lt_of_get ho)]; exact ho, recEnc_keeps hr (keeps_of_kept hk F)⟩

/-! ## `firstP` -/

def firstMods : List MlS := [hzJ, hzFm, ovX] ++ declMods

theorem firstMods_fix : ∀ z ∈ hzFixed, z ∉ firstMods := by decide

/-- **`firstP`**: `hz_j` is the first record declaring `ov_key`, `ℓ` when none. -/
theorem firstP_step {C : Ctx} {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D)
    {F r2 capD ℓ a : Nat} {L : Array IDeclaration} (hdr : DeclsRel C F r2 capD C.H L) (hℓ : L.size = ℓ)
    (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hfix : HzFix C r2 ℓ a Γ) (key : NIdx)
    (hK : Γ.get ovKey = some (Enc.idxW key)) :
    Step (Inv (σ := σ) C s Γ [] D) firstP (fun t => ∃ Γ', Γ'.get hzJ = some (BitVec.ofNat 64 ((firstW L key).getD ℓ)) ∧
      (∀ z, z ∉ firstMods → Γ'.get z = Γ.get z) ∧ Inv C s Γ' [] D t) := by
  have hle : L.size ≤ capD := hdr.2.1
  have hD' : ∀ x ∈ ovVars, x ∈ D := fun x hx => hD x (List.mem_append_left _ hx)
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  unfold firstP
  refine step_seq (step_assignI hzJ (vv hzN) (BitVec.ofNat 64 ℓ) (hDz _ (by simp [hzVars])) (by simpa [sev, vv] using hfix.n)) ?_
  refine step_seq (step_assignI hzFm (.const 0) 0 (hDz _ (by simp [hzVars])) rfl) ?_
  -- the invariant: below `m` nothing declares the key (`hz_j = ℓ`), or `hz_j` holds the first and `m = ℓ`
  let J : Nat → Prop := fun m => (∀ i, i < m → declW key L[i]! = false)
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => C' = C ∧ ∃ m, m ≤ ℓ ∧ Γ'.get hzFm = some (BitVec.ofNat 64 m) ∧
      ((J m ∧ Γ'.get hzJ = some (BitVec.ofNat 64 ℓ)) ∨
        (m = ℓ ∧ Γ'.get hzJ = some (BitVec.ofNat 64 ((firstW L key).getD ℓ)))) ∧
      (∀ z, z ∉ firstMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => C' = C ∧ Γ'.get hzJ = some (BitVec.ofNat 64 ((firstW L key).getD ℓ)) ∧
      (∀ z, z ∉ firstMods → Γ'.get z = Γ.get z))
    C _ ⟨rfl, 0, Nat.zero_le _, by simp (config := {decide := true}) [T.Env.get_cons],
      Or.inl ⟨fun i h => absurd h (by omega), by simp (config := {decide := true}) [T.Env.get_cons]⟩,
      frame_cons (frame_cons (fun _ _ => rfl) hzJ (by simp [firstMods]) _) hzFm (by simp [firstMods]) _⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨hC, gJ, hag⟩, hq⟩ => by subst C'; exact ⟨hn, Γ', gJ, hag, hq⟩)
  intro C' Γ' ⟨hC, m, hm, gM, hJ, hag⟩
  subst C'
  have hfx := hzFix_frame hfix hag firstMods_fix
  refine ⟨bw (m < ℓ), sev_lowerV _ _ _ _ _ gM hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : m = ℓ := by have := bw_eq0' h0; omega
    subst this
    refine ⟨rfl, ?_, hag⟩
    rcases hJ with ⟨hJ, gJ⟩ | ⟨-, gJ⟩
    · have : firstW L key = none := List.find?_eq_none.mpr (fun i hi => by
        have := hJ i (by rw [← hℓ]; exact List.mem_range.mp hi); simp [this])
      rw [this]; exact gJ
    · exact gJ
  · have hlt := bw_ne0' h1
    rcases hJ with ⟨hJ, gJ⟩ | ⟨rfl, -⟩
    swap
    · omega
    obtain ⟨o, ho, hro⟩ := regAt hdr m (by omega)
    refine step_seq (step_loadW ovX (slotE kRB hzFm 1) _ _ ho (hD' _ (by simp [ovVars]))
      (by rw [sev_slot _ C kRB hzFm r2 m 1 hfx.rb gM (by omega)])) ?_
    refine step_cont (declP_step hD' hro (by simp (config := {decide := true}) [T.Env.get_cons])
      key (by rw [get_cons_ne _ _ _ _ (by decide), hag _ (by decide)]; exact hK)) (fun t ⟨Γ2, gF, hag2, ht2⟩ => ?_)
    have g2 : ∀ z, z ∉ firstMods → Γ2.get z = Γ.get z := by
      intro z hz
      have h1 : z ∉ declMods := fun h => hz (by simp [firstMods, h])
      have h2 : z ≠ ovX := fun e => hz (by simp [firstMods, e])
      rw [hag2 z h1, get_cons_ne _ _ _ _ h2]; exact hag z hz
    have gM2 : Γ2.get hzFm = some (BitVec.ofNat 64 m) := by
      rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gM
    have hdm : L[m] = L[m]! := (getElem!_pos L m (by omega)).symm
    refine step_here (step_ifI _ _ (sev_eqC _ ovFL 0 _ gF) (fun h0 => ?_) (fun h0 => ?_)) ht2
    · -- not declared here: on
      have hnd : declW key L[m]! = false := by
        rw [← hdm]
        cases e : L[m].names.contains key
        · exact e
        · exact absurd (ite10_ne h0) (by rw [e]; decide)
      refine fun t ht => (step_assignI hzFm (.op .add [vv hzFm, .const 1]) _ (hDz _ (by simp [hzVars]))
        (sev_succV _ hzFm m gM2) t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, C, _, ⟨rfl, m + 1, by omega,
          by simp (config := {decide := true}) [T.Env.get_cons],
          Or.inl ⟨fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
            · exact hJ i h
            · exact hnd, by rw [get_cons_ne _ _ _ _ (by decide), hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gJ⟩,
          frame_cons g2 hzFm (by simp [firstMods]) _⟩, hq⟩)
    · -- declared here: the first
      have hd : declW key L[m]! = true := by
        rw [← hdm]
        cases e : L[m].names.contains key
        · exact absurd (ite10_eq h0) (by rw [e]; simp)
        · exact e
      have hfirst : firstW L key = some m := find_range_of (by omega) hd hJ
      refine step_seq (step_assignI hzJ (vv hzFm) _ (hDz _ (by simp [hzVars])) (by simpa [sev, vv] using gM2)) ?_
      refine fun t ht => (step_assignI hzFm (vv hzN) (BitVec.ofNat 64 ℓ) (hDz _ (by simp [hzVars]))
        (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide), g2 _ (by decide)]; exact hfix.n) t ht).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, C, _, ⟨rfl, ℓ, Nat.le_refl _, by simp (config := {decide := true}) [T.Env.get_cons],
          Or.inr ⟨rfl, by rw [hfirst]; simp (config := {decide := true}) [T.Env.get_cons]⟩,
          frame_cons (frame_cons g2 hzJ (by simp [firstMods]) _) hzFm (by simp [firstMods]) _⟩, hq⟩)

end ConPanqueque.Prelude
