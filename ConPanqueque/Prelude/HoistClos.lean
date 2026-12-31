import ConPanqueque.Prelude.HoistEdge
import ConPanqueque.Prelude.HoistModel

/-! # The closure of an operation

`HzSt`: what the pass knows throughout (the registry, its records' denotations, the procedures, the pins).
`expandP_step`: expanding record `k` marks every unreached record after `i` it has an edge to;
`closureP_step`: the codes end with no record pending at `i` and every expanded record closed. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- What the pass knows throughout. -/
structure HzSt (C0 : Ctx) (s : AState) (F r2 capD ℓ : Nat) (L : Array IDeclaration) (P : Pins) : Prop where
  hok : CtxOK C0
  hc : WC.MxCodes C0
  hst : ConRon.Bridge.StateOK s
  hdr : DeclsRel C0 F r2 capD C0.H L
  hℓ : L.size = ℓ
  hcap : 8 * (r2 + 1 + capD) < 2 ^ 64
  hden : ∀ k, k < ℓ → ∀ x ∈ exprsOf L[k]!, ∃ e, denoteE s.store x = some e
  hnames : ∀ k, k < ℓ → ∀ h ∈ L[k]!.names, ∃ nm, denoteN s.store.ns h = some nm
  hEB : ∀ j, ecell C0 j = ConPanqueque.Start.ecb j
  hb : ConPanqueque.Start.PinBlock C0.EH P
  h63 : P.names.size = 63

theorem HzSt.hℓcap {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) : ℓ ≤ capD := by rw [← hz.hℓ]; exact hz.hdr.2.1

theorem HzSt.hℓ61 {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) : 8 * ℓ < 2 ^ 64 := by have := hz.hℓcap; have := hz.hcap; omega

/-- The registry in the pass's heap. -/
theorem HzSt.drH {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {a : Nat} {Tv : Nat → Nat} {H : List (BitVec 64)}
    (hh : HzHeap C0.H r2 ℓ a Tv H) : DeclsRel (ctxH C0 H) F r2 capD H L :=
  declsRel_kept hz.hdr hh.kept (by have := hh.len; have := hh.base; omega)

theorem HzSt.drK {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {a : Nat} {Tv : Nat → Nat} {H : List (BitVec 64)}
    (hh : HzHeap C0.H r2 ℓ a Tv H) : ∀ H', (ctxH C0 H).H <+: H' → DeclsRel (ctxH (ctxH C0 H) H') F r2 capD H' L :=
  fun _H' hp => hz.drH (hzHeap_prefix hh hp)

/-- Record `k`'s slot and encoding, at the pass's heap. -/
theorem HzSt.recAt {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {a : Nat} {Tv : Nat → Nat} {H : List (BitVec 64)}
    (hh : HzHeap C0.H r2 ℓ a Tv H) {k : Nat} (hk : k < ℓ) :
    ∃ o, H[r2 + 1 + k]? = some (cellA C0 o) ∧ RecEnc C0 F H o L[k]! := by
  obtain ⟨o, ho, hr⟩ := regAt (hz.drH hh) k (by rw [hz.hℓ]; exact hk)
  exact ⟨o, ho, by rw [getElem!_pos L k (by rw [hz.hℓ]; exact hk)]; exact hr⟩

/-- Reading a code. -/
theorem readT_step {C0 : Ctx} {s : AState} {Γ : Env} {D : List MlS} (hD : hzV ∈ D) {r2 ℓ a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ) (x : MlS)
    {k : Nat} (hk : k < ℓ) (hℓ : 8 * ℓ < 2 ^ 64) (hx : Γ.get x = some (BitVec.ofNat 64 k)) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.assign .local hzV (.load .one (slotE hzA x 0)))
      (Inv (ctxH C0 H) s ((hzV, BitVec.ofNat 64 (Tv k)) :: Γ) [] D) :=
  step_loadW (C := ctxH C0 H) hzV (slotE hzA x 0) (a + k) _ (hh.t k hk) hD
    (by rw [sev_slot _ _ hzA x a k 0 hfix.ta hx (by omega)]; rfl)

/-- Writing a code. -/
theorem writeT_step {C0 : Ctx} (hok : CtxOK C0) {s : AState} {Γ : Env} {D : List MlS} {r2 ℓ a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ) (x : MlS)
    {k : Nat} (hk : k < ℓ) (hℓ : 8 * ℓ < 2 ^ 64) (hx : Γ.get x = some (BitVec.ofNat 64 k)) (ev : ExpHOL 64) (v : Nat)
    (hv : sev Γ ev = some (BitVec.ofNat 64 v)) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.store (slotE hzA x 0) ev)
      (fun t => HzHeap C0.H r2 ℓ a (upd Tv k v) (H.set (a + k) (BitVec.ofNat 64 v)) ∧
        Inv (ctxH C0 (H.set (a + k) (BitVec.ofNat 64 v))) s Γ [] D t) := by
  have hl := hh.len
  refine fun t ht => (T.step_heapStoreI (ctxOK_ctxH hok) (slotE hzA x 0) ev (a + k) (by show a + k < H.length; omega)
    (BitVec.ofNat 64 v) (by rw [sev_slot _ _ hzA x a k 0 hfix.ta hx (by omega)]; rfl) hv t ht).imp id
    (fun ⟨hn, hq⟩ => ⟨hn, hzHeap_setT hh hk v, hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def expandMods : List MlS := [hzDk, hzM, hzV] ++ edgeMods

theorem expandMods_fix : ∀ z ∈ hzFixed, z ∉ expandMods := by decide

/-- Codes only ever go from `0` to something. -/
def MonoT (ℓ : Nat) (Tv Tv' : Nat → Nat) : Prop := ∀ j, j < ℓ → Tv j ≠ 0 → Tv' j = Tv j

theorem monoT_refl (ℓ : Nat) (Tv : Nat → Nat) : MonoT ℓ Tv Tv := fun _ _ _ => rfl

theorem monoT_trans {ℓ : Nat} {T1 T2 T3 : Nat → Nat} (h1 : MonoT ℓ T1 T2) (h2 : MonoT ℓ T2 T3) : MonoT ℓ T1 T3 :=
  fun j hj h0 => by rw [h2 j hj (by rw [h1 j hj h0]; exact h0), h1 j hj h0]

theorem monoT_upd {ℓ : Nat} {Tv : Nat → Nat} {j v : Nat} (h0 : Tv j = 0) : MonoT ℓ Tv (upd Tv j v) :=
  fun j' _ hj' => by
    simp only [upd]
    split
    · rename_i e; subst e; exact absurd h0 hj'
    · rfl

theorem codeLe_upd {ℓ : Nat} {Tv : Nat → Nat} (h : CodeLe ℓ Tv) {j v : Nat} (hv : v ≤ 2 * ℓ) : CodeLe ℓ (upd Tv j v) :=
  fun j' hj' => by simp only [upd]; split; exact hv; exact h j' hj'

theorem bv_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]

/-- **Expanding record `k`.** -/
theorem expandP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ)
    {i k : Nat} (hik : i < k) (hk : k < ℓ) (hI : Γ.get hzI = some (BitVec.ofNat 64 i))
    (hK : Γ.get hzK = some (BitVec.ofNat 64 k)) (hP1 : Γ.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)))
    (hci : CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv)
    (hcl : ClosedX (EdgeW s.store L) ℓ i Tv (fun k' m => k' = k ∧ i + 1 ≤ m)) (hTk : Tv k = 2 * i + 2)
    (hle : CodeLe ℓ Tv) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) expandP (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧
      CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv' ∧ ClosedX (EdgeW s.store L) ℓ i Tv' (fun _ _ => False) ∧
      Tv' k = 2 * i + 2 ∧ CodeLe ℓ Tv' ∧ MonoT ℓ Tv Tv' ∧
      (∀ z, z ∉ expandMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hℓ8 := hz.hℓ61
  have hRk : ReachW s.store P.names L i k := by
    rcases ci_val hci hk (by omega) with ⟨t, hti, -, hT⟩ | ⟨-, -, hR⟩
    · omega
    · exact hR
  unfold expandP
  obtain ⟨ok, hok0, hrk⟩ := regAt hz.hdr k (by rw [hz.hℓ]; exact hk)
  rw [← getElem!_pos L k (by rw [hz.hℓ]; exact hk)] at hrk
  have hok' : H[r2 + 1 + k]? = some (cellA C0 ok) := by
    rw [hh.kept _ (lt_of_get hok0)]; exact hok0
  refine step_seq (step_loadW (C := ctxH C0 H) hzDk (slotE kRB hzK 1) _ _ hok' (hDz _ (by simp [hzVars]))
    (by rw [sev_slot _ _ kRB hzK r2 k 1 hfix.rb hK (by omega)]; rfl)) ?_
  refine step_seq (step_assignI hzM (.op .add [vv hzI, .const 1]) (BitVec.ofNat 64 (i + 1)) (hDz _ (by simp [hzVars]))
    (sev_succV _ hzI i (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hI))) ?_
  let Γ0 : Env := (hzM, BitVec.ofNat 64 (i + 1)) :: (hzDk, cellA C0 ok) :: Γ
  have g0 : ∀ z, z ∉ expandMods → Γ0.get z = Γ.get z := fun z hz' => by
    rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, expandMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, expandMods]))]
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' Tv' m, C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧
      CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv' ∧
      ClosedX (EdgeW s.store L) ℓ i Tv' (fun k' m' => k' = k ∧ m ≤ m') ∧ Tv' k = 2 * i + 2 ∧ CodeLe ℓ Tv' ∧
      MonoT ℓ Tv Tv' ∧ i + 1 ≤ m ∧ m ≤ ℓ ∧ Γ'.get hzM = some (BitVec.ofNat 64 m) ∧
      Γ'.get hzDk = some (cellA C0 ok) ∧ (∀ z, z ∉ expandMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H' Tv', C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧
      CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv' ∧ ClosedX (EdgeW s.store L) ℓ i Tv' (fun _ _ => False) ∧
      Tv' k = 2 * i + 2 ∧ CodeLe ℓ Tv' ∧ MonoT ℓ Tv Tv' ∧ (∀ z, z ∉ expandMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) Γ0 ⟨H, Tv, i + 1, rfl, hh, hci, hcl, hTk, hle, monoT_refl ℓ Tv, Nat.le_refl _, by omega,
      by simp (config := {decide := true}) [Γ0, T.Env.get_cons], by simp (config := {decide := true}) [Γ0, T.Env.get_cons], g0⟩
    ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', Tv', hC, hh', hci', hcl', hTk', hle', hmo, hag⟩, hq⟩ => by
      subst hC; exact ⟨hn, H', Tv', Γ', hh', hci', hcl', hTk', hle', hmo, hag, hq⟩)
  intro C' Γ' ⟨H', Tv', m, hC, hh', hci', hcl', hTk', hle', hmo, hm1, hm2, gM, gDk, hag⟩
  subst hC
  have hfx := hzFix_frame hfix hag expandMods_fix
  refine ⟨bw (m < ℓ), sev_lowerV _ _ _ _ _ gM hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : m = ℓ := by have := bw_eq0' h0; omega
    subst this
    refine ⟨H', Tv', rfl, hh', hci', fun k' hk' hT m' hm' he him hne => ?_, hTk', hle', hmo, hag⟩
    rcases hcl' k' hk' hT m' hm' he him hne with ⟨-, h⟩ | h
    · omega
    · exact Or.inr h
  · have hlt := bw_ne0' h1
    have gK : Γ'.get hzK = some (BitVec.ofNat 64 k) := by rw [hag _ (by decide)]; exact hK
    have gI : Γ'.get hzI = some (BitVec.ofNat 64 i) := by rw [hag _ (by decide)]; exact hI
    have gP1 : Γ'.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)) := by rw [hag _ (by decide)]; exact hP1
    -- one candidate `m`
    refine step_seq (Q := fun t => ∃ H2 Tv2 Γ2, HzHeap C0.H r2 ℓ a Tv2 H2 ∧
        CI (SeedW P.names L) (EdgeW s.store L) ℓ i Tv2 ∧
        ClosedX (EdgeW s.store L) ℓ i Tv2 (fun k' m' => k' = k ∧ m + 1 ≤ m') ∧ Tv2 k = 2 * i + 2 ∧ CodeLe ℓ Tv2 ∧
        MonoT ℓ Tv Tv2 ∧ Γ2.get hzM = some (BitVec.ofNat 64 m) ∧ Γ2.get hzDk = some (cellA C0 ok) ∧
        (∀ z, z ∉ expandMods → Γ2.get z = Γ.get z) ∧ Inv (ctxH C0 H2) s Γ2 [] D t)
      (step_ifI _ _ (sev_eqv _ hzM hzK _ _ gM gK) (fun he => ?_) (fun he => ?_)) ?_
    · -- `m = k`: skip
      have emk : m = k := (bv_eq_iff (by omega) (by omega)).mp (ite10_ne he)
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H', Tv', Γ', hh', hci',
        fun k' hk' hT m' hm' he' him hne => ?_, hTk', hle', hmo, gM, gDk, hag, hq⟩)
      rcases hcl' k' hk' hT m' hm' he' him hne with ⟨e1, e2⟩ | h
      · rcases Nat.lt_or_ge m' (m + 1) with h3 | h3
        · exfalso; have : m' = m := by omega
          subst this; subst e1; exact hne emk
        · exact Or.inl ⟨e1, h3⟩
      · exact Or.inr h
    · have nmk : m ≠ k := fun e => ite10_eq he (by rw [e])
      refine step_seq (readT_step (hDz _ (by simp [hzVars])) hh' hfx hzM hlt hℓ8 gM) ?_
      have gV : T.Env.get ((hzV, BitVec.ofNat 64 (Tv' m)) :: Γ') hzV = some (BitVec.ofNat 64 (Tv' m)) := by
        simp (config := {decide := true}) [T.Env.get_cons]
      refine step_ifI _ _ (sev_eqC _ hzV 0 _ gV) (fun hz0 => ?_) (fun hz0 => ?_)
      · -- unreached: the edge test
        have hT0 : Tv' m = 0 := (bv_eq_iff (by have := hle' m hlt; omega) (by omega)).mp (ite10_ne hz0)
        have gag : ∀ z, z ∉ expandMods → T.Env.get ((hzV, BitVec.ofNat 64 (Tv' m)) :: Γ') z = Γ.get z :=
          fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, expandMods]))]; exact hag z hz'
        refine step_cont (edgeP_step (C := ctxH C0 H') (ctxOK_ctxH hz.hok) (mxCodes_ctxH hz.hc H') hz.hst hD hz.hℓ hz.hcap
          (hz.drK hh') (hzFix_ctxH (hzFix_frame hfix gag expandMods_fix) H') (recEnc_keeps hrk (keeps_of_kept hh'.kept F))
          (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gDk)
          (hz.hden k hk) hlt (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gM) (hz.hnames m hlt))
          (fun t ⟨H2, Γ2, e, hp2, gE, he, hag2, ht2⟩ => ?_)
        refine step_here ?_ ht2
        have hh2 := hzHeap_prefix hh' hp2
        have g2 : ∀ z, z ∉ expandMods → Γ2.get z = Γ.get z := fun z hz' => by
          rw [hag2 z (fun e => hz' (by simp [expandMods, e]))]; exact gag z hz'
        have gM2 : Γ2.get hzM = some (BitVec.ofNat 64 m) := by
          rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gM
        have gDk2 : Γ2.get hzDk = some (cellA C0 ok) := by
          rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gDk
        have hfx2 := hzFix_frame hfix g2 expandMods_fix
        refine step_ifI _ _ (sev_eqC _ hzE 0 _ gE) (fun he0 => ?_) (fun he0 => ?_)
        · -- no edge
          have hef : e = false := by
            cases e
            · rfl
            · exact absurd (ite10_ne he0) (by decide)
          have hne : ¬ EdgeW s.store L k m := fun hE => by
            rw [hef] at he; exact absurd (he.mpr hE) (by decide)
          refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H2, Tv', Γ2, hh2, hci',
            fun k' hk' hT m' hm' he' him hne' => ?_, hTk', hle', hmo, gM2, gDk2, g2, hq⟩)
          rcases hcl' k' hk' hT m' hm' he' him hne' with ⟨e1, e2⟩ | h
          · rcases Nat.lt_or_ge m' (m + 1) with h3 | h3
            · exfalso; have : m' = m := by omega
              subst this; subst e1; exact hne he'
            · exact Or.inl ⟨e1, h3⟩
          · exact Or.inr h
        · -- an edge: mark `m`
          have het : e = true := by
            cases e
            · exact absurd (ite10_eq he0) (by decide)
            · rfl
          have hE : EdgeW s.store L k m := he.mp het
          have hRm : ReachW s.store P.names L i m := .step hRk hE (by omega) nmk
          refine fun t ht => (writeT_step hz.hok hh2 hfx2 hzM hlt hℓ8 gM2 (vv hzP1) (2 * i + 1)
            (by simp only [sev, vv]; rw [g2 _ (by decide)]; exact hP1) t ht).imp id
            (fun ⟨hn, hh3, hq⟩ => ⟨hn, _, _, Γ2, hh3, ci_mark hci' hlt hT0 hRm,
              fun k' hk' hT m' hm' he' him hne' => ?_,
              by show (if k = m then 2 * i + 1 else Tv' k) = 2 * i + 2; rw [ite_eq_right (fun e => nmk e.symm)]; exact hTk',
              codeLe_upd hle' (by omega), monoT_trans hmo (monoT_upd hT0), gM2, gDk2, g2, hq⟩)
          have hcm := closed_mark hcl' hT0 k' hk' hT m' hm' he' him hne'
          rcases hcm with ⟨e1, e2⟩ | h
          · rcases Nat.lt_or_ge m' (m + 1) with h3 | h3
            · right; have : m' = m := by omega
              subst this; simp [upd]
            · exact Or.inl ⟨e1, h3⟩
          · exact Or.inr h
      · -- already reached
        have hT0 : Tv' m ≠ 0 := fun e => ite10_eq hz0 (by rw [e])
        refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H', Tv', _, hh', hci',
          fun k' hk' hT m' hm' he' him hne' => ?_, hTk', hle', hmo,
          by rw [get_cons_ne _ _ _ _ (by decide)]; exact gM, by rw [get_cons_ne _ _ _ _ (by decide)]; exact gDk,
          fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, expandMods]))]; exact hag z hz', hq⟩)
        rcases hcl' k' hk' hT m' hm' he' him hne' with ⟨e1, e2⟩ | h
        · rcases Nat.lt_or_ge m' (m + 1) with h3 | h3
          · right; have : m' = m := by omega
            subst this; exact hT0
          · exact Or.inl ⟨e1, h3⟩
        · exact Or.inr h
    · intro t ⟨H2, Tv2, Γ2, hh2, hci2, hcl2, hTk2, hle2, hmo2, gM2, gDk2, hag2, ht2⟩
      refine (step_assignI hzM (.op .add [vv hzM, .const 1]) _ (hDz _ (by simp [hzVars])) (sev_succV _ hzM m gM2)
        t ht2).imp id (fun ⟨hn, hq⟩ => ⟨hn, _, _, ⟨H2, Tv2, m + 1, rfl, hh2, hci2, hcl2, hTk2, hle2, hmo2, by omega, by omega,
          by simp (config := {decide := true}) [T.Env.get_cons], by rw [get_cons_ne _ _ _ _ (by decide)]; exact gDk2,
          fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, expandMods]))]; exact hag2 z hz'⟩, hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem sev_neZ (Γ : Env) (x : MlS) (a : BitVec 64) (hx : Γ.get x = some a) :
    sev Γ (.cmp .notEqual (vv x) (.const 0)) = some (if a = 0 then 0 else 1) := by
  simp only [sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1; by_cases h : a = 0 <;> simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h]

def scanMods : List MlS := [hzK, hzCh] ++ expandMods

theorem scanMods_fix : ∀ z ∈ hzFixed, z ∉ scanMods := by decide

/-- Every seed of `i` reached. -/
def SeedsIn (P : Pins) (L : Array IDeclaration) (ℓ i : Nat) (Tv : Nat → Nat) : Prop :=
  ∀ j, SeedW P.names L i j → j < ℓ ∧ Tv j ≠ 0

theorem seedsIn_mono {P : Pins} {L : Array IDeclaration} {ℓ i : Nat} {Tv Tv' : Nat → Nat} (h : SeedsIn P L ℓ i Tv)
    (hm : MonoT ℓ Tv Tv') : SeedsIn P L ℓ i Tv' := fun j hj => by
  obtain ⟨h1, h2⟩ := h j hj; exact ⟨h1, by rw [hm j h1 h2]; exact h2⟩

/-- The scan's state. -/
structure ScanSt (P : Pins) (L : Array IDeclaration) (st : EStore) (ℓ i : Nat) (Tv : Nat → Nat) : Prop where
  ci : CI (SeedW P.names L) (EdgeW st L) ℓ i Tv
  cl : ClosedX (EdgeW st L) ℓ i Tv (fun _ _ => False)
  le : CodeLe ℓ Tv
  sd : SeedsIn P L ℓ i Tv

/-- **One scan** over the records after `i`: each pending one expanded; a scan that expands nothing leaves
none pending. -/
theorem scan_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ)
    {i : Nat} (hi : i < ℓ) (hI : Γ.get hzI = some (BitVec.ofNat 64 i))
    (hP1 : Γ.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1))) (hP2 : Γ.get hzP2 = some (BitVec.ofNat 64 (2 * i + 2)))
    (hss : ScanSt P L s.store ℓ i Tv) (hK : Γ.get hzK = some (BitVec.ofNat 64 (i + 1)))
    (hCh : Γ.get hzCh = some 0) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.while (.cmp .lower (vv hzK) (vv hzN)) scanBody)
      (fun t => ∃ H' Tv' Γ' c, HzHeap C0.H r2 ℓ a Tv' H' ∧ ScanSt P L s.store ℓ i Tv' ∧
        Γ'.get hzCh = some (boolW c) ∧ (c = false → ∀ k, k < ℓ → Tv' k ≠ 2 * i + 1) ∧
        (∀ z, z ∉ scanMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hℓ8 := hz.hℓ61
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' Tv' k c, C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧ ScanSt P L s.store ℓ i Tv' ∧
      i + 1 ≤ k ∧ k ≤ ℓ ∧ Γ'.get hzK = some (BitVec.ofNat 64 k) ∧ Γ'.get hzCh = some (boolW c) ∧
      (c = false → ∀ k', i < k' → k' < k → Tv' k' ≠ 2 * i + 1) ∧ (∀ z, z ∉ scanMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H' Tv' c, C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧ ScanSt P L s.store ℓ i Tv' ∧
      Γ'.get hzCh = some (boolW c) ∧ (c = false → ∀ k, k < ℓ → Tv' k ≠ 2 * i + 1) ∧
      (∀ z, z ∉ scanMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) Γ ⟨H, Tv, i + 1, false, rfl, hh, hss, Nat.le_refl _, by omega, hK, hCh,
      fun _ k' h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', Tv', c, hC, hh', hss', gC, hc, hag⟩, hq⟩ => by
      subst hC; exact ⟨hn, H', Tv', Γ', c, hh', hss', gC, hc, hag, hq⟩)
  intro C' Γ' ⟨H', Tv', k, c, hC, hh', hss', hk1, hk2, gK, gC, hc, hag⟩
  subst hC
  have hfx := hzFix_frame hfix hag scanMods_fix
  refine ⟨bw (k < ℓ), sev_lowerV _ _ _ _ _ gK hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : k = ℓ := by have := bw_eq0' h0; omega
    subst this
    refine ⟨H', Tv', c, rfl, hh', hss', gC, fun hcf k' hk' => ?_, hag⟩
    by_cases hik : i < k'
    · exact hc hcf k' hik hk'
    · intro hT
      rcases hss'.ci.new k' hk' (by
        cases ht : tgtOf (Reach (SeedW P.names L) (EdgeW s.store L)) i k' with
        | none => rfl
        | some t' => rw [hss'.ci.old k' hk' t' ht] at hT; omega) with h | ⟨-, hR⟩
      · omega
      · exact hik (reach_gt seedW_lt hR)
  · have hlt := bw_ne0' h1
    have gI : Γ'.get hzI = some (BitVec.ofNat 64 i) := by rw [hag _ (by decide)]; exact hI
    have gP1 : Γ'.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1)) := by rw [hag _ (by decide)]; exact hP1
    have gP2 : Γ'.get hzP2 = some (BitVec.ofNat 64 (2 * i + 2)) := by rw [hag _ (by decide)]; exact hP2
    refine step_seq (readT_step (hDz _ (by simp [hzVars])) hh' hfx hzK hlt hℓ8 gK) ?_
    refine step_seq (Q := fun t => ∃ H2 Tv2 Γ2 c2, HzHeap C0.H r2 ℓ a Tv2 H2 ∧ ScanSt P L s.store ℓ i Tv2 ∧
        Γ2.get hzK = some (BitVec.ofNat 64 k) ∧ Γ2.get hzCh = some (boolW c2) ∧
        (c2 = false → ∀ k', i < k' → k' < k + 1 → Tv2 k' ≠ 2 * i + 1) ∧ (∀ z, z ∉ scanMods → Γ2.get z = Γ.get z) ∧
        Inv (ctxH C0 H2) s Γ2 [] D t)
      (step_ifI _ _ (sev_eqv _ hzV hzP1 (BitVec.ofNat 64 (Tv' k)) _ (by simp (config := {decide := true}) [T.Env.get_cons])
        (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gP1)) (fun hp => ?_) (fun hp => ?_)) ?_
    · -- pending: expand it
      have hTp : Tv' k = 2 * i + 1 := (bv_eq_iff (by have := hss'.le k hlt; omega) (by omega)).mp (ite10_ne hp)
      have gag : ∀ z, z ∉ scanMods → T.Env.get ((hzV, BitVec.ofNat 64 (Tv' k)) :: Γ') z = Γ.get z := fun z hz' => by
        rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods, expandMods]))]; exact hag z hz'
      refine step_cont (writeT_step hz.hok hh' (hzFix_frame hfix gag scanMods_fix) hzK hlt hℓ8
        (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gK) (vv hzP2) (2 * i + 2)
        (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide)]; exact gP2)) (fun t ⟨hh2, ht2⟩ => ?_)
      refine step_here ?_ ht2
      refine step_seq (step_assignI hzCh (.const 1) (boolW true) (hDz _ (by simp [hzVars])) rfl) ?_
      intro t ht3
      have gag3 : ∀ z, z ∉ scanMods → T.Env.get ((hzCh, boolW true) :: (hzV, BitVec.ofNat 64 (Tv' k)) :: Γ') z = Γ.get z :=
        fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods]))]; exact gag z hz'
      have hci2 := ci_done hss'.ci hlt hTp
      have hcl2 := closed_done hss'.cl hTp
      have sd2 : SeedsIn P L ℓ i (upd Tv' k (2 * i + 2)) := fun j hj => by
        obtain ⟨h1, h2⟩ := hss'.sd j hj
        refine ⟨h1, ?_⟩
        simp only [upd]; split
        · omega
        · exact h2
      refine (expandP_step hz hD hh2 (hzFix_frame hfix gag3 scanMods_fix) (by omega) hlt
        (by rw [gag3 _ (by decide)]; exact hI) (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gK)
        (by rw [gag3 _ (by decide)]; exact hP1) hci2 hcl2 (by simp [upd]) (codeLe_upd hss'.le (by omega)) t ht3).imp id
        (fun ⟨hn, H3, Tv3, Γ3, hh3, hci3, hcl3, _, hle3, hmo3, hag3, hq⟩ => ⟨hn, H3, Tv3, Γ3, true, hh3,
          ⟨hci3, hcl3, hle3, seedsIn_mono sd2 hmo3⟩, ?_, ?_, fun h => absurd h (by decide), fun z hz' => ?_, hq⟩)
      · rw [hag3 _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gK
      · rw [hag3 _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]
      · rw [hag3 z (fun e => hz' (by simp [scanMods, e]))]; exact gag3 z hz'
    · -- not pending
      have hTp : Tv' k ≠ 2 * i + 1 := fun e => ite10_eq hp (by rw [e])
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H', Tv', _, c, hh', hss',
        by rw [get_cons_ne _ _ _ _ (by decide)]; exact gK, by rw [get_cons_ne _ _ _ _ (by decide)]; exact gC,
        fun hcf k' h1 h2 => ?_, fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods, expandMods]))]; exact hag z hz', hq⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
      · exact hc hcf k' h1 h2
      · exact hTp
    · intro t ⟨H2, Tv2, Γ2, c2, hh2, hss2, gK2, gC2, hc2, hag2, ht2⟩
      refine (step_assignI hzK (.op .add [vv hzK, .const 1]) _ (hDz _ (by simp [hzVars])) (sev_succV _ hzK k gK2)
        t ht2).imp id (fun ⟨hn, hq⟩ => ⟨hn, _, _, ⟨H2, Tv2, k + 1, c2, rfl, hh2, hss2, by omega, by omega,
          by simp (config := {decide := true}) [T.Env.get_cons], by rw [get_cons_ne _ _ _ _ (by decide)]; exact gC2,
          hc2, fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods]))]; exact hag2 z hz'⟩, hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- **The closure of operation `i`**: scans until none is pending. -/
theorem closureP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {a : Nat}
    {Tv : Nat → Nat} {H : List (BitVec 64)} (hh : HzHeap C0.H r2 ℓ a Tv H) (hfix : HzFix C0 r2 ℓ a Γ)
    {i : Nat} (hi : i < ℓ) (hI : Γ.get hzI = some (BitVec.ofNat 64 i))
    (hP1 : Γ.get hzP1 = some (BitVec.ofNat 64 (2 * i + 1))) (hP2 : Γ.get hzP2 = some (BitVec.ofNat 64 (2 * i + 2)))
    (hss : ScanSt P L s.store ℓ i Tv) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) closureP
      (fun t => ∃ H' Tv' Γ', HzHeap C0.H r2 ℓ a Tv' H' ∧ ScanSt P L s.store ℓ i Tv' ∧
        (∀ k, k < ℓ → Tv' k ≠ 2 * i + 1) ∧ (∀ z, z ∉ scanMods → Γ'.get z = Γ.get z) ∧
        Inv (ctxH C0 H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  unfold closureP
  refine step_seq (step_assignI hzCh (.const 1) (boolW true) (hDz _ (by simp [hzVars])) rfl) ?_
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' Tv' c, C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧ ScanSt P L s.store ℓ i Tv' ∧
      Γ'.get hzCh = some (boolW c) ∧ (c = false → ∀ k, k < ℓ → Tv' k ≠ 2 * i + 1) ∧
      (∀ z, z ∉ scanMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H' Tv', C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a Tv' H' ∧ ScanSt P L s.store ℓ i Tv' ∧
      (∀ k, k < ℓ → Tv' k ≠ 2 * i + 1) ∧ (∀ z, z ∉ scanMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) _ ⟨H, Tv, true, rfl, hh, hss, by simp (config := {decide := true}) [T.Env.get_cons],
      fun h => absurd h (by decide),
      fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods]))]⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', Tv', hC, hh', hss', hnp, hag⟩, hq⟩ => by
      subst hC; exact ⟨hn, H', Tv', Γ', hh', hss', hnp, hag, hq⟩)
  intro C' Γ' ⟨H', Tv', c, hC, hh', hss', gC, hc, hag⟩
  subst hC
  refine ⟨if boolW c = 0 then 0 else 1, sev_neZ _ hzCh _ gC, fun h0 => ?_, fun h1 => ?_⟩
  · have hcf : c = false := by
      cases c
      · rfl
      · exact absurd h0 (by decide)
    exact ⟨H', Tv', rfl, hh', hss', hc hcf, hag⟩
  · unfold closureBody
    refine step_seq (step_assignI hzCh (.const 0) 0 (hDz _ (by simp [hzVars])) rfl) ?_
    have gI : Γ'.get hzI = some (BitVec.ofNat 64 i) := by rw [hag _ (by decide)]; exact hI
    refine step_seq (step_assignI hzK (.op .add [vv hzI, .const 1]) (BitVec.ofNat 64 (i + 1)) (hDz _ (by simp [hzVars]))
      (sev_succV _ hzI i (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gI))) ?_
    have gag : ∀ z, z ∉ scanMods → T.Env.get ((hzK, BitVec.ofNat 64 (i + 1)) :: (hzCh, 0) :: Γ') z = Γ.get z :=
      fun z hz' => by
        rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, scanMods]))]
        exact hag z hz'
    refine fun t ht => (scan_step hz hD hh' (hzFix_frame hfix gag scanMods_fix) hi (by rw [gag _ (by decide)]; exact hI)
      (by rw [gag _ (by decide)]; exact hP1) (by rw [gag _ (by decide)]; exact hP2) hss'
      (by simp (config := {decide := true}) [T.Env.get_cons]) (by simp (config := {decide := true}) [T.Env.get_cons])
      t ht).imp id
      (fun ⟨hn, H2, Tv2, Γ2, c2, hh2, hss2, gC2, hc2, hag2, hq⟩ => ⟨hn, _, _, ⟨H2, Tv2, c2, rfl, hh2, hss2, gC2, hc2,
        fun z hz' => by rw [hag2 z hz']; exact gag z hz'⟩, hq⟩)

end ConPanqueque.Prelude
