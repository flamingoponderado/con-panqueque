import ConPanqueque.Prelude.HoistOut

/-! # The hoist pass

`hoistP_spec`: the pass rewrites the registry at `kRB` (`L`) into `hoistI` — con-leche's ground hoist on
handles (`HoistW.lean`) — writing only the registry's slots and fresh cells above the heap; the
continuation runs at that registry. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem allocP_congr {C C' : Ctx} (h1 : C.HB = C'.HB) (h2 : C.HN = C'.HN) (x : MlS) (eN : ExpHOL 64)
    (rest : ProgHOL 64) : allocP C x eN rest = allocP C' x eN rest := by
  unfold allocP; rw [h1, h2]

theorem shl4_ofNat (i : Nat) (hi : 16 * i < 2 ^ 64) : BitVec.ofNat 64 i <<< (4 : Nat) = BitVec.ofNat 64 (8 * (2 * i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i * 2 ^ 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (2 * i) < 2 ^ 64)]
  omega

theorem frame_sub {Γ Γ0 : Env} {l : List MlS} (hl : ∀ x ∈ l, x ∈ hzVars ++ ovVars)
    (h : ∀ z, z ∉ l → Γ.get z = Γ0.get z) : ∀ z, z ∉ hzVars ++ ovVars → Γ.get z = Γ0.get z :=
  fun z hz => h z (fun e => hz (hl z e))

/-- **The hoist pass.** -/
theorem hoistP_spec {β : Type} {C0 : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (hD : ∀ x ∈ ovVars ++ hzVars, x ∈ D) {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) (hRB : Γ.get kRB = some (cellA C0 r2)) {Cp : Ctx} (hHB : Cp.HB = C0.HB)
    (hHN : Cp.HN = C0.HN) {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ H' Γ', C0.H.length ≤ H'.length →
      (∀ c, c < C0.H.length → (c < r2 + 1 ∨ r2 + 1 + capD ≤ c) → H'[c]? = C0.H[c]?) →
      (∀ y, y ∉ hzVars ++ ovVars → Γ'.get y = Γ.get y) →
      DeclsRel (ctxH C0 H') F r2 capD H' (hoistI s.store P.names L).toArray →
      SpecR (Inv (ctxH C0 H') s Γ' [] D) rest s m R) :
    SpecR (Inv C0 s Γ M D) (hoistP Cp rest) s m R := by
  suffices hM : SpecR (Inv C0 s Γ [] D) (hoistP Cp rest) s m R from
    fun t ht => hM t ⟨ht.sr, ht.env, fun _ _ h => absurd h (by simp), ht.decl⟩
  have hDz : ∀ x ∈ hzVars, x ∈ D := fun x hx => hD x (List.mem_append_right _ hx)
  have hℓ8 := hz.hℓ61
  have hdr := hz.hdr
  unfold hoistP
  refine specR_loadW hzN (vv kRB) r2 _ hdr.1 (hDz _ (by simp [hzVars])) (by simpa [sev, vv] using hRB) ?_
  rw [hz.hℓ]
  refine specR_ifI _ (bw (ℓ < 2 ^ 58)) (sev_ltC _ hzN ℓ (2 ^ 58) (by simp (config := {decide := true}) [T.Env.get_cons])
    (by omega) (by omega)) (fun h1 => ?_) (fun _ => specR_hangI)
  have hℓ58 : ℓ < 2 ^ 58 := bw_ne0' h1
  rw [allocP_congr hHB hHN]
  refine specR_allocI (C := C0) hzA _ (2 * ℓ) (by omega) (hDz _ (by simp [hzVars]))
    (fun v => by
      simp only [sev, vv, T.Env.get_cons, show hzN ≠ hzA by decide, ite_false,
        show (4 : BitVec 64).toNat = 4 from rfl, show (4 : Nat) < 64 by decide, ite_true,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
      rw [shl4_ofNat ℓ (by omega)])
    (fun H' ws hp hws hroom => ?_)
  have hHl : C0.H.length ≤ H'.length := hp.length_le
  unfold hoistRestP
  refine specR_assignI hzCb _ (cellA C0 (H'.length + ℓ)) (hDz _ (by simp [hzVars]))
    (by
      simp only [sev, vv, T.Env.get_cons, show hzA ≠ hzCb by decide, show hzN ≠ hzCb by decide, show hzN ≠ hzA by decide,
        ite_false, ite_true, show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
      rw [shl3 ℓ (by omega), cellA_add]) ?_
  refine specR_assignI hzK (.const 0) 0 (hDz _ (by simp [hzVars])) rfl ?_
  let Γ1 : Env := (hzK, 0) :: (hzCb, cellA C0 (H'.length + ℓ)) :: (hzA, cellA C0 H'.length) :: (hzN, BitVec.ofNat 64 ℓ) :: Γ
  have hfix1 : HzFix C0 r2 ℓ H'.length Γ1 := ⟨by simp (config := {decide := true}) [Γ1, T.Env.get_cons, hRB],
    by simp (config := {decide := true}) [Γ1, T.Env.get_cons], by simp (config := {decide := true}) [Γ1, T.Env.get_cons],
    by simp (config := {decide := true}) [Γ1, T.Env.get_cons]⟩
  have g1 : ∀ y, y ∉ hzVars ++ ovVars → Γ1.get y = Γ.get y := fun y hy => by
    rw [get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars])), get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars])),
      get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars])), get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars]))]
  have hkept1 : ∀ c, c < C0.H.length → (H' ++ ws)[c]? = C0.H[c]? := fun c hc => by
    rw [List.getElem?_append_left (by omega)]
    obtain ⟨r, hr⟩ := hp; rw [← hr, List.getElem?_append_left hc]
  -- the set-up
  refine specR_cont (initP_step hz.hok hdr hz.hℓ hz.hcap hDz hkept1 hHl (by rw [List.length_append, hws]) hfix1
    (by simp (config := {decide := true}) [Γ1, T.Env.get_cons])) (fun t ⟨H2, Γ2, hh2, hag2, ht2⟩ => ?_)
  refine specR_here ?_ ht2
  have hfix2 := hzFix_frame hfix1 (mods := initMods) hag2 (by decide)
  have g2 : ∀ y, y ∉ hzVars ++ ovVars → Γ2.get y = Γ.get y := fun y hy =>
    (frame_sub (l := initMods) (by decide) hag2 y hy).trans (g1 y hy)
  -- the outer loop
  refine specR_assignI hzI (.const 0) 0 (hDz _ (by simp [hzVars])) rfl ?_
  refine specR_cont (outerP_step hz hD hh2 (hzFix_cons hfix2 hzI (by decide) 0)
    (by simp (config := {decide := true}) [T.Env.get_cons]) (fun k _ => rfl)) (fun t ⟨H3, Tv3, Γ3, hh3, hcodes, hag3, ht3⟩ => ?_)
  refine specR_here ?_ ht3
  have hfix3 := hzFix_frame (hzFix_cons hfix2 hzI (by decide) 0) hag3 recordMods_fix
  have g3 : ∀ y, y ∉ hzVars ++ ovVars → Γ3.get y = Γ.get y := fun y hy => by
    rw [frame_sub (l := recordMods) (by decide) hag3 y hy, get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars]))]
    exact g2 y hy
  -- the write-back
  refine specR_assignI hzW (.const 0) 0 (hDz _ (by simp [hzVars])) rfl ?_
  refine specR_assignI hzP (.const 0) 0 (hDz _ (by simp [hzVars])) rfl ?_
  have ho0 : OutSt C0.H r2 capD ℓ H'.length (tgtW s.store P.names L) H3 [] :=
    ⟨fun c hc _ => hh3.kept c hc, hh3.base, hh3.len, fun k hk => by rw [hh3.t k hk, hcodes k hk], hh3.cp,
      fun j hj => absurd hj (by simp)⟩
  refine specR_cont (outP_step hz hDz ho0 (hzFix_cons (hzFix_cons hfix3 hzW (by decide) 0) hzP (by decide) 0)
    (by simp (config := {decide := true}) [T.Env.get_cons]) (by simp (config := {decide := true}) [T.Env.get_cons]))
    (fun t ⟨H4, Γ4, ho4, hag4, ht4⟩ => ?_)
  refine specR_here ?_ ht4
  have g4 : ∀ y, y ∉ hzVars ++ ovVars → Γ4.get y = Γ.get y := fun y hy => by
    rw [frame_sub (l := outMods) (by decide) hag4 y hy, get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars])),
      get_cons_ne _ _ _ _ (fun e => hy (by simp [e, hzVars]))]
    exact g3 y hy
  exact hk H4 Γ4 (by have := ho4.len; have := ho4.base; omega) ho4.kept g4 (declsRel_out hz ho4)

end ConPanqueque.Prelude
