import ConPanqueque.Prelude.HoistMent

/-! # Edges

* `nameStep_step`: for the name at `hz_pa + 8`, `hz_e` is set when the record at `hz_dk` mentions it and its
  first declaring record is `hz_m`;
* `edgeP_step`: over the names of record `hz_m`, `hz_e` says whether `EdgeW` holds. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem hzFix_ctxH {C : Ctx} {r2 ℓ a : Nat} {Γ : Env} (h : HzFix C r2 ℓ a Γ) (H : List (BitVec 64)) :
    HzFix (ctxH C H) r2 ℓ a Γ := ⟨h.rb, h.n, h.ta, h.cb⟩

theorem hzFix_of_ctxH {C : Ctx} {r2 ℓ a : Nat} {Γ : Env} {H : List (BitVec 64)} (h : HzFix (ctxH C H) r2 ℓ a Γ) :
    HzFix C r2 ℓ a Γ := ⟨h.rb, h.n, h.ta, h.cb⟩

def nameMods : List MlS := [hzE, ovKey] ++ firstMods ++ mentPMods

theorem nameMods_fix : ∀ z ∈ hzFixed, z ∉ nameMods := by decide

/-- **One name of record `m`.** -/
theorem nameStep_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D)
    {F r2 capD ℓ a : Nat} {L : Array IDeclaration} (hℓ : L.size = ℓ) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64)
    (hdrK : ∀ H', C.H <+: H' → DeclsRel (ctxH C H') F r2 capD H' L) (hfix : HzFix C r2 ℓ a Γ)
    {pn : Nat} {h : NIdx} (hns : ConPanqueque.T.Ind.Elems C.H pn [h]) (hPa : Γ.get hzPa = some (cellA C pn))
    {nm : ConLeche.Name} (hnm : denoteN s.store.ns h = some nm) {ok : Nat} {dk : IDeclaration}
    (hrk : RecEnc C F C.H ok dk) (hDk : Γ.get hzDk = some (cellA C ok))
    (hden : ∀ x ∈ exprsOf dk, ∃ e, denoteE s.store x = some e)
    {m : Nat} (hm : m < ℓ) (hM : Γ.get hzM = some (BitVec.ofNat 64 m)) {e0 : Bool} (hE : Γ.get hzE = some (boolW e0)) :
    Step (Inv (σ := σ) C s Γ [] D) nameStep
      (fun t => ∃ H' Γ' e1, C.H <+: H' ∧ Γ'.get hzE = some (boolW e1) ∧
        (e1 = true ↔ e0 = true ∨ ((∃ x ∈ exprsOf dk, Ment s.store h x) ∧ firstW L h = some m)) ∧
        (∀ z, z ∉ nameMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hDo : ∀ x ∈ ovVars, x ∈ D := fun x hx => hD x (List.mem_append_left _ hx)
  unfold nameStep
  refine step_cont (mentP_step hok hc hst hDz hns hPa hnm hrk hDk hden) (fun t ⟨H1, Γ1, b, hp1, gM1, hb, hag1, ht1⟩ => ?_)
  refine step_here ?_ ht1
  have g1 : ∀ z, z ∉ nameMods → Γ1.get z = Γ.get z := fun z hz =>
    hag1 z (fun e => hz (by simp [nameMods, e]))
  refine step_ifI _ _ (sev_eqC _ hzMf 0 _ gM1) (fun h0 => ?_) (fun h0 => ?_)
  · -- not mentioned
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (ite10_ne h0) (by decide)
    refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H1, Γ1, e0, hp1,
      by rw [hag1 _ (by decide)]; exact hE, ?_, g1, hq⟩)
    subst hbf
    constructor
    · exact Or.inl
    · rintro (h' | ⟨hx, -⟩)
      · exact h'
      · exact absurd (hb.mpr hx) (by decide)
  · have hbt : b = true := by
      cases b
      · exact absurd (ite10_eq h0) (by decide)
      · rfl
    have hfx1 := hzFix_frame hfix g1 nameMods_fix
    have gPa1 : Γ1.get hzPa = some (cellA C pn) := by rw [g1 _ (by decide)]; exact hPa
    have hname : H1[pn + 1]? = some (Enc.idxW h) := ConPanqueque.T.Decl.get_prefix (by simpa using hns 0 (by simp)) hp1
    refine step_seq (step_loadW (C := ctxH C H1) ovKey (offE hzPa 1) (pn + 1) _ hname (hDo _ (by simp [ovVars]))
      (sev_off _ _ hzPa pn 1 gPa1)) ?_
    refine step_cont (firstP_step (C := ctxH C H1) hD (hdrK H1 hp1) hℓ hcap
      (hzFix_ctxH (hzFix_cons hfx1 ovKey (by decide) (Enc.idxW h)) H1) h
      (by simp (config := {decide := true}) [T.Env.get_cons])) (fun t ⟨Γ2, gJ, hag2, ht2⟩ => ?_)
    refine step_here ?_ ht2
    have g2 : ∀ z, z ∉ nameMods → Γ2.get z = Γ.get z := fun z hz => by
      rw [hag2 z (fun e => hz (by simp [nameMods, e])), get_cons_ne _ _ _ _ (fun e => hz (by simp [e, nameMods]))]
      exact g1 z hz
    have gM2 : Γ2.get hzM = some (BitVec.ofNat 64 m) := by rw [g2 _ (by decide)]; exact hM
    have hfirst : (firstW L h).getD ℓ = m ↔ firstW L h = some m := by
      constructor
      · intro e
        cases hf : firstW L h with
        | none => rw [hf] at e; simp at e; omega
        | some j => rw [hf] at e; simp at e; rw [e]
      · intro e; rw [e]; rfl
    have hfl : (firstW L h).getD ℓ ≤ ℓ := by
      cases hf : firstW L h with
      | none => simp
      | some j =>
        have := (find_range_some hf).1
        simp; omega
    refine step_ifI _ _ (sev_eqv _ hzJ hzM _ _ gJ gM2) (fun he => ?_) (fun he => ?_)
    · have hj : (firstW L h).getD ℓ = m := by
        have := ite10_ne he
        have h1 : ((firstW L h).getD ℓ) % 2 ^ 64 = m % 2 ^ 64 := by
          have := congrArg BitVec.toNat this; simpa using this
        rw [Nat.mod_eq_of_lt (by have := hdrK H1 hp1; have := (hdrK H1 hp1).2.1; omega),
          Nat.mod_eq_of_lt (by have := (hdrK H1 hp1).2.1; omega)] at h1
        exact h1
      refine fun t ht => (step_assignI hzE (.const 1) (boolW true) (hDz _ (by simp [hzVars])) rfl t ht).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, H1, _, true, hp1, by simp (config := {decide := true}) [T.Env.get_cons], ?_,
          frame_cons g2 hzE (by simp [nameMods]) _, hq⟩)
      constructor
      · intro _; exact Or.inr ⟨hb.mp hbt, hfirst.mp hj⟩
      · intro _; rfl
    · have hj : (firstW L h).getD ℓ ≠ m := fun e => ite10_eq he (by rw [e])
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H1, Γ2, e0, hp1,
        by rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide), hag1 _ (by decide)]; exact hE, ?_, g2, hq⟩)
      constructor
      · exact Or.inl
      · rintro (h' | ⟨-, hf⟩)
        · exact h'
        · exact absurd (hfirst.mpr hf) hj

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def edgeMods : List MlS := [hzE, hzDm, hzTm, hzBm, hzQn, hzQ, hzPa] ++ nameMods

theorem edgeMods_fix : ∀ z ∈ hzFixed, z ∉ edgeMods := by decide

theorem keeps_prefix {H H' : List (BitVec 64)} (hp : H <+: H') (F : Nat) : KeepsAbove F H H' :=
  fun _ _ _ hv => ConPanqueque.T.Decl.get_prefix hv hp

theorem recEnc_prefix {C : Ctx} {F : Nat} {H H' : List (BitVec 64)} {o : Nat} {d : IDeclaration}
    (h : RecEnc C F H o d) (hp : H <+: H') : RecEnc C F H' o d := recEnc_keeps h (keeps_prefix hp F)

/-- **The edge test.** -/
theorem edgeP_step {C : Ctx} (hok : CtxOK C) (hc : WC.MxCodes C) {s : AState} (hst : ConRon.Bridge.StateOK s)
    {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D)
    {F r2 capD ℓ a : Nat} {L : Array IDeclaration} (hℓ : L.size = ℓ) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64)
    (hdrK : ∀ H', C.H <+: H' → DeclsRel (ctxH C H') F r2 capD H' L) (hfix : HzFix C r2 ℓ a Γ)
    {ok : Nat} {dk : IDeclaration} (hrk : RecEnc C F C.H ok dk) (hDk : Γ.get hzDk = some (cellA C ok))
    (hden : ∀ x ∈ exprsOf dk, ∃ e, denoteE s.store x = some e)
    {m : Nat} (hm : m < ℓ) (hM : Γ.get hzM = some (BitVec.ofNat 64 m))
    (hnames : ∀ h ∈ L[m]!.names, ∃ nm, denoteN s.store.ns h = some nm) :
    Step (Inv (σ := σ) C s Γ [] D) edgeP
      (fun t => ∃ H' Γ' e, C.H <+: H' ∧ Γ'.get hzE = some (boolW e) ∧
        (e = true ↔ ∃ h ∈ L[m]!.names, firstW L h = some m ∧ ∃ x ∈ exprsOf dk, Ment s.store h x) ∧
        (∀ z, z ∉ edgeMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hdr := hdrK C.H (List.prefix_refl _)
  rw [ctxH_self] at hdr
  have hle : L.size ≤ capD := hdr.2.1
  unfold edgeP
  refine step_seq (step_assignI hzE (.const 0) (boolW false) (hDz _ (by simp [hzVars])) rfl) ?_
  obtain ⟨om, hom, hrm⟩ := regAt hdr m (by omega)
  have hLm : L[m]! = L[m] := getElem!_pos L m (by omega)
  refine step_seq (step_loadW hzDm (slotE kRB hzM 1) _ _ hom (hDz _ (by simp [hzVars]))
    (by rw [sev_slot _ C kRB hzM r2 m 1 (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hfix.rb)
      (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hM) (by omega)])) ?_
  refine step_seq (step_loadW hzTm (vv hzDm) om _ (recEnc_tag hrm) (hDz _ (by simp [hzVars]))
    (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
  let Γ1 : Env := (hzTm, BitVec.ofNat 64 (tagOf L[m])) :: (hzDm, cellA C om) :: (hzE, boolW false) :: Γ
  have g1 : ∀ z, z ∉ edgeMods → Γ1.get z = Γ.get z := fun z hz => by
    rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])), get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])),
      get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods]))]
  have hfx1 := hzFix_frame hfix g1 edgeMods_fix
  have gDk1 : Γ1.get hzDk = some (cellA C ok) := by rw [g1 _ (by decide)]; exact hDk
  have gM1 : Γ1.get hzM = some (BitVec.ofNat 64 m) := by rw [g1 _ (by decide)]; exact hM
  refine step_ifI _ _ (sev_eqC Γ1 hzTm 4 (BitVec.ofNat 64 (tagOf L[m])) (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]))
    (fun h4 => ?_) (fun h4 => ?_)
  · -- a block: each member's name
    have ht4 : tagOf L[m] = 4 := tagOf_inj (tagOf_lt _) (by omega) (ite10_ne h4)
    generalize hdm : L[m] = dm at hrm ht4 hLm
    cases dm with
    | indDecl block nP =>
      obtain ⟨-, -, -, -, ob, hob, h3, h4', h59, -⟩ := hrm
      obtain ⟨os, hlen, hblk, hcie, -⟩ := h4' C.H (fun _ _ _ h => h)
      refine step_seq (step_loadW hzBm (offE hzDm 2) (om + 2) _ h3 (hDz _ (by simp [hzVars]))
        (sev_off _ C hzDm om 2 (by simp (config := {decide := true}) [T.Env.get_cons]))) ?_
      refine step_seq (step_loadW hzQn (vv hzBm) ob _ hblk.1 (hDz _ (by simp [hzVars]))
        (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
      refine step_seq (step_assignI hzQ (.const 0) 0 (hDz _ (by simp [hzVars])) rfl) ?_
      let Γ2 : Env := (hzQ, 0) :: (hzQn, BitVec.ofNat 64 (os.map (cellA C)).length) :: (hzBm, cellA C ob) ::
        (hzTm, BitVec.ofNat 64 (tagOf (IDeclaration.indDecl block nP))) :: (hzDm, cellA C om) :: (hzE, boolW false) :: Γ
      have g2 : ∀ z, z ∉ edgeMods → Γ2.get z = Γ.get z := fun z hz => by
        rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])), get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])),
          get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])), get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])),
          get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])), get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods]))]
      let Pq : Nat → Prop := fun q => ∃ i, ∃ hi : i < block.length, i < q ∧ firstW L block[i].name = some m ∧
        ∃ x ∈ exprsOf dk, Ment s.store block[i].name x
      refine fun t ht => (step_whileCE (s := s) (D := D) _ _
        (fun C' Γ' => ∃ H' q e, C' = ctxH C H' ∧ C.H <+: H' ∧ q ≤ os.length ∧ Γ'.get hzQ = some (BitVec.ofNat 64 q) ∧
          Γ'.get hzE = some (boolW e) ∧ (e = true ↔ Pq q) ∧ (∀ z, z ∉ edgeMods → Γ'.get z = Γ.get z) ∧
          Γ'.get hzBm = some (cellA C ob) ∧ Γ'.get hzQn = some (BitVec.ofNat 64 os.length))
        (fun C' Γ' => ∃ H' e, C' = ctxH C H' ∧ C.H <+: H' ∧ Γ'.get hzE = some (boolW e) ∧ (e = true ↔ Pq os.length) ∧
          (∀ z, z ∉ edgeMods → Γ'.get z = Γ.get z))
        C Γ2 ⟨C.H, 0, false, (ctxH_self C).symm, List.prefix_refl _, Nat.zero_le _,
          by simp (config := {decide := true}) [Γ2, T.Env.get_cons],
          by simp (config := {decide := true}) [Γ2, T.Env.get_cons],
          ⟨fun h => absurd h (by decide), fun ⟨i, _, hi, _⟩ => absurd hi (by omega)⟩, g2,
          by simp (config := {decide := true}) [Γ2, T.Env.get_cons],
          by simp (config := {decide := true}) [Γ2, T.Env.get_cons]⟩ ?_ t (by exact ht)).imp id
        (fun ⟨hn, C', Γ', ⟨H', e, hC, hp', gE, he, hag⟩, hq⟩ => by
          subst hC
          refine ⟨hn, H', Γ', e, hp', gE, ?_, hag, hq⟩
          rw [he, hLm]
          constructor
          · rintro ⟨i, hi, -, hf, hx⟩
            exact ⟨block[i].name, List.mem_map.mpr ⟨block[i], List.getElem_mem hi, rfl⟩, hf, hx⟩
          · rintro ⟨h, hh, hf, hx⟩
            obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hh
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hci
            exact ⟨i, hi, by omega, hf, hx⟩)
      intro C' Γ' ⟨H', q, e, hC, hp', hq, gQ, gE, he, hag, gBm, gQn⟩
      subst hC
      refine ⟨bw (q < os.length), sev_lowerV _ _ _ _ _ gQ gQn (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
      · have : q = os.length := by have := bw_eq0' h0; omega
        subst this; exact ⟨H', e, rfl, hp', gE, he, hag⟩
      · have hlt := bw_ne0' h1
        have hqb : q < block.length := by omega
        have hbi := hblk.2 q (by simpa using hlt)
        simp only [List.getElem_map] at hbi
        have hce := hcie q hqb hlt
        refine step_seq (step_loadW (C := ctxH C H') hzPa (slotE hzBm hzQ 1) _ _ (ConPanqueque.T.Decl.get_prefix hbi hp')
          (hDz _ (by simp [hzVars])) (by rw [sev_slot _ _ hzBm hzQ ob q 1 gBm gQ (by omega)]; rfl)) ?_
        have hnmq : block[q].name ∈ (IDeclaration.indDecl block nP).names := List.mem_map.mpr ⟨block[q], List.getElem_mem hqb, rfl⟩
        obtain ⟨nmq, hnmq'⟩ := hnames _ (by rw [hLm]; exact hnmq)
        have hel : ConPanqueque.T.Ind.Elems (ctxH C H').H os[q] [block[q].name] := by
          intro j hj
          simp at hj; subst hj
          have := hce.1.1
          rw [← name_cons_val] at this
          show H'[os[q] + 1 + 0]? = some (Enc.idxW [block[q].name][0])
          simpa using ConPanqueque.T.Decl.get_prefix this hp'
        have hag' : ∀ z, z ∉ edgeMods → T.Env.get ((hzPa, cellA C os[q]) :: Γ') z = Γ.get z := fun z hz => by
          rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods]))]; exact hag z hz
        refine step_cont (nameStep_step (C := ctxH C H') (e0 := e) (ctxOK_ctxH hok) (mxCodes_ctxH hc H') hst hD hℓ hcap
          (fun H'' hp'' => hdrK H'' (hp'.trans hp'')) (hzFix_ctxH (hzFix_frame hfix hag' edgeMods_fix) H') hel
          (by simp (config := {decide := true}) [T.Env.get_cons]; rfl) hnmq' (recEnc_prefix hrk hp')
          (by rw [hag' _ (by decide)]; exact hDk) hden hm (by rw [hag' _ (by decide)]; exact hM)
          (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gE)) (fun t ⟨H2, Γ3, e1, hp2, gE2, he1, hag2, ht2⟩ => ?_)
        refine step_here ?_ ht2
        have gQ3 : Γ3.get hzQ = some (BitVec.ofNat 64 q) := by
          rw [hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gQ
        refine fun t ht => (step_assignI hzQ (.op .add [vv hzQ, .const 1]) _ (hDz _ (by simp [hzVars])) (sev_succV _ hzQ q gQ3)
          t ht).imp id (fun ⟨hn, hq'⟩ => ⟨hn, _, _, ⟨H2, q + 1, e1, by rw [ctxH_ctxH], hp'.trans hp2, by omega,
            by simp (config := {decide := true}) [T.Env.get_cons], by rw [get_cons_ne _ _ _ _ (by decide)]; exact gE2,
            ?_, fun z hz => ?_, ?_, ?_⟩, hq'⟩)
        · rw [he1, he]
          constructor
          · rintro (⟨i, hi, hiq, hf, hx⟩ | ⟨hx, hf⟩)
            · exact ⟨i, hi, by omega, hf, hx⟩
            · exact ⟨q, hqb, by omega, hf, hx⟩
          · rintro ⟨i, hi, hiq, hf, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hiq with hiq | rfl
            · exact Or.inl ⟨i, hi, hiq, hf, hx⟩
            · exact Or.inr ⟨hx, hf⟩
        · rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods])), hag2 z (fun e => hz (by simp [edgeMods, e]))]
          exact hag' z hz
        · rw [get_cons_ne _ _ _ _ (by decide), hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gBm
        · rw [get_cons_ne _ _ _ _ (by decide), hag2 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gQn
    | _ => simp [tagOf] at ht4
  · -- a value record: its name
    have hn4 : tagOf L[m] ≠ 4 := fun e => ite10_eq h4 (by rw [e])
    have hv : isVal L[m] = true := isVal_of_tag hn4
    have hname := name_of_val hrm hv
    obtain ⟨nmv, hnmv⟩ := hnames (valName L[m]) (by rw [hLm, names_val hv]; simp)
    refine step_seq (step_assignI hzPa (vv hzDm) (cellA C om) (hDz _ (by simp [hzVars]))
      (by simp (config := {decide := true}) [sev, vv, Γ1, T.Env.get_cons])) ?_
    have hag' : ∀ z, z ∉ edgeMods → T.Env.get ((hzPa, cellA C om) :: Γ1) z = Γ.get z := fun z hz => by
      rw [get_cons_ne _ _ _ _ (fun e => hz (by simp [e, edgeMods]))]; exact g1 z hz
    refine fun t ht => (nameStep_step (e0 := false) hok hc hst hD hℓ hcap hdrK (hzFix_frame hfix hag' edgeMods_fix)
      (fun j hj => by simp at hj; subst hj; simpa using hname) (by simp (config := {decide := true}) [T.Env.get_cons])
      hnmv hrk (by rw [hag' _ (by decide)]; exact hDk) hden hm (by rw [hag' _ (by decide)]; exact hM)
      (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]) t ht).imp id
      (fun ⟨hn, H', Γ', e1, hp', gE, he1, hag2, hq⟩ => ⟨hn, H', Γ', e1, hp', gE, ?_,
        fun z hz => by rw [hag2 z (fun e => hz (by simp [edgeMods, e]))]; exact hag' z hz, hq⟩)
    rw [he1, hLm, names_val hv]
    constructor
    · rintro (h' | ⟨hx, hf⟩)
      · exact absurd h' (by decide)
      · exact ⟨_, List.mem_singleton_self _, hf, hx⟩
    · rintro ⟨h, hh, hf, hx⟩
      rw [List.mem_singleton] at hh; subst hh
      exact Or.inr ⟨hx, hf⟩

end ConPanqueque.Prelude
