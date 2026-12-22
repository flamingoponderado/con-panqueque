import ConPanqueque.T.Decl.GenSpec
import ConPanqueque.T.Decl.CertGen
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Builder functions

A builder is a Pancake function that allocates a register block, stores its parameters there, runs a
generated register program and returns a term, a list of equations or a list of certificate statements read
off the registers.  `bld_spec` derives its spec from the generator's `Sim`.
-/

namespace ConPanqueque.T.Decl.Gen

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl

set_option autoImplicit false

def gL := ofString "gen_l"
def gS := ofString "gen_s"
/-- A builder's locals. -/
def bL : List MlS := [gB, gX, gY, gZ, gK, gL, gS]

/-! ## Reading lists off the registers -/

/-- The handle list of the registers `xs`, into `gL`. -/
def elP (C : Ctx) : List Nat → ProgHOL 64 → ProgHOL 64
  | [], rest => .seq (.assign .local gL (.const 0)) rest
  | x :: xs, rest => elP C xs (ldRg gX x (alloc2 C gZ (vv gX) (vv gL) (.seq (.assign .local gL (vv gZ)) rest)))

/-- The statement list of the registers `L`, into `gS`. -/
def stP (C : Ctx) : List StR → ProgHOL 64 → ProgHOL 64
  | [], rest => .seq (.assign .local gS (.const 0)) rest
  | (hs, c) :: L, rest => stP C L (elP C hs (ldRg gX c
      (alloc3 C gZ (vv gL) (vv gX) (vv gS) (.seq (.assign .local gS (vv gZ)) rest))))

/-- The equation list of the registers `L`, into `gS`. -/
def prP (C : Ctx) : List (Nat × Nat) → ProgHOL 64 → ProgHOL 64
  | [], rest => .seq (.assign .local gS (.const 0)) rest
  | (a, b) :: L, rest => prP C L (ldRg gX a (ldRg gY b
      (alloc3 C gZ (vv gX) (vv gY) (vv gS) (.seq (.assign .local gS (vv gZ)) rest))))

section
variable {σ : Type}

theorem get_cons_ne {Γ : Env} {x y : MlS} {v : BitVec 64} (h : x ≠ y) : Env.get ((y, v) :: Γ) x = Γ.get x := by
  rw [Env.get_cons, ite_eq_right h]
theorem get_cons_eq {Γ : Env} {x : MlS} {v : BitVec 64} : Env.get ((x, v) :: Γ) x = some v := by
  rw [Env.get_cons, ite_eq_left rfl]

/-- `gB` and `gS` are kept. -/
def KeepBS (Γ' Γ : Env) : Prop := Γ'.get gB = Γ.get gB ∧ Γ'.get gS = Γ.get gS

theorem specR_elPI {β : Type} {C : Ctx} (hok : CtxOK C) {D : List MlS} (hD : ∀ x, x ∈ bL → x ∈ D) {o N : Nat}
    {rg : List EIdx} {s : AState} {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} :
    ∀ (xs : List Nat) (es : List EIdx), Ats rg xs es → ∀ (H : List (BitVec 64)) (Γ : Env) (rest : ProgHOL 64),
      RegsAt H o N rg → Γ.get gB = some (cellA C o) →
      (∀ H' Γ' w, H <+: H' → Γ'.get gL = some w → EList C.HB H' w es → KeepBS Γ' Γ →
        SpecR (Inv (ctxH C H') s Γ' [] D) rest s K R) →
      SpecR (Inv (ctxH C H) s Γ [] D) (elP C xs rest) s K R
  | [], [], _, H, Γ, rest, _, _, hk => by
    unfold elP
    refine specR_assignI gL (.const 0) 0 (hD _ (by decide)) rfl ?_
    exact hk H _ 0 (List.prefix_refl _) get_cons_eq rfl ⟨get_cons_ne (by decide), get_cons_ne (by decide)⟩
  | x :: xs, e :: es, ⟨hx, hxs⟩, H, Γ, rest, hr, hb, hk => by
    unfold elP
    refine specR_elPI hok hD xs es hxs H Γ _ hr hb (fun H1 Γ1 w hp1 hw hl hkp => ?_)
    refine specR_ldRI (C := ctxH C H1) (hr.mono hp1) (by rw [hkp.1]; exact hb) gX (hD _ (by decide)) x
      (List.getElem?_eq_some_iff.mp hx).1 ?_
    rw [hx.getD]
    refine specR_alloc2I (ctxOK_H hok H1) gZ (vv gX) (vv gL) (Enc.idxW e) w (hD _ (by decide))
      (fun v => by rw [sev_vv, get_cons_ne (by decide), get_cons_eq])
      (fun v => by rw [sev_vv, get_cons_ne (by decide), get_cons_ne (by decide)]; exact hw) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws (Enc.idxW e) w hws
    have h4 := img2_prefix H2 ws (Enc.idxW e) w hws
    have hp12 : H1 <+: _ := (hp2 : H1 <+: H2).trans h4
    refine specR_assignI gL (vv gZ) (cellA C H2.length) (hD _ (by decide)) (by rw [sev_vv, get_cons_eq]; rfl) ?_
    exact hk _ _ _ (hp1.trans hp12) get_cons_eq ⟨H2.length, w, rfl, g0, g1, eList_mono hp12 es w hl⟩
      ⟨by rw [get_cons_ne (by decide), get_cons_ne (by decide), get_cons_ne (by decide)]; exact hkp.1,
        by rw [get_cons_ne (by decide), get_cons_ne (by decide), get_cons_ne (by decide)]; exact hkp.2⟩

theorem specR_stPI {β : Type} {C : Ctx} (hok : CtxOK C) {D : List MlS} (hD : ∀ x, x ∈ bL → x ∈ D) {o N : Nat}
    {rg : List EIdx} {s : AState} {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} :
    ∀ (L : List StR) (E : List (List EIdx × EIdx)), Rel2 (RelS rg) L E → ∀ (H : List (BitVec 64)) (Γ : Env)
      (rest : ProgHOL 64), RegsAt H o N rg → Γ.get gB = some (cellA C o) →
      (∀ H' Γ' w, H <+: H' → Γ'.get gS = some w → StList C.HB H' w E → Γ'.get gB = Γ.get gB →
        SpecR (Inv (ctxH C H') s Γ' [] D) rest s K R) →
      SpecR (Inv (ctxH C H) s Γ [] D) (stP C L rest) s K R
  | [], [], _, H, Γ, rest, _, _, hk => by
    unfold stP
    refine specR_assignI gS (.const 0) 0 (hD _ (by decide)) rfl ?_
    exact hk H _ 0 (List.prefix_refl _) get_cons_eq rfl (get_cons_ne (by decide))
  | (hs, c) :: L, (ehs, ec) :: E, ⟨⟨hx, hc⟩, hL⟩, H, Γ, rest, hr, hb, hk => by
    unfold stP
    refine specR_stPI hok hD L E hL H Γ _ hr hb (fun H1 Γ1 w hp1 hw hl hkp => ?_)
    refine specR_elPI hok hD hs ehs hx H1 Γ1 _ (hr.mono hp1) (by rw [hkp]; exact hb) (fun H2 Γ2 v hp2 hv hel hk2 => ?_)
    refine specR_ldRI (C := ctxH C H2) ((hr.mono hp1).mono hp2) (by rw [hk2.1, hkp]; exact hb) gX (hD _ (by decide)) c
      (List.getElem?_eq_some_iff.mp hc).1 ?_
    rw [hc.getD]
    refine specR_alloc3I (ctxOK_H hok H2) gZ (vv gL) (vv gX) (vv gS) v (Enc.idxW ec) w (hD _ (by decide))
      (fun _ => by rw [sev_vv, get_cons_ne (by decide), get_cons_ne (by decide)]; exact hv)
      (fun _ => by rw [sev_vv, get_cons_ne (by decide), get_cons_eq])
      (fun _ => by rw [sev_vv, get_cons_ne (by decide), get_cons_ne (by decide), hk2.2]; exact hw)
      (fun H3 ws hp3 hws => ?_)
    obtain ⟨g0, g1, g2⟩ := img3_get H3 ws v (Enc.idxW ec) w hws
    have h4 := img3_prefix H3 ws v (Enc.idxW ec) w hws
    have hp23 : H2 <+: _ := (hp3 : H2 <+: H3).trans h4
    refine specR_assignI gS (vv gZ) (cellA C H3.length) (hD _ (by decide)) (by rw [sev_vv, get_cons_eq]; rfl) ?_
    exact hk _ _ _ ((hp1.trans hp2).trans hp23) get_cons_eq
      ⟨H3.length, v, w, rfl, g0, eList_mono hp23 _ _ hel, g1, g2, stList_mono (hp2.trans hp23) E w hl⟩
      (by rw [get_cons_ne (by decide), get_cons_ne (by decide), get_cons_ne (by decide), hk2.1]; exact hkp)

theorem specR_prPI {β : Type} {C : Ctx} (hok : CtxOK C) {D : List MlS} (hD : ∀ x, x ∈ bL → x ∈ D) {o N : Nat}
    {rg : List EIdx} {s : AState} {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} :
    ∀ (L : List (Nat × Nat)) (E : List (EIdx × EIdx)), Rel2 (RelP rg) L E → ∀ (H : List (BitVec 64)) (Γ : Env)
      (rest : ProgHOL 64), RegsAt H o N rg → Γ.get gB = some (cellA C o) →
      (∀ H' Γ' w, H <+: H' → Γ'.get gS = some w → PairList C.HB H' w E → Γ'.get gB = Γ.get gB →
        SpecR (Inv (ctxH C H') s Γ' [] D) rest s K R) →
      SpecR (Inv (ctxH C H) s Γ [] D) (prP C L rest) s K R
  | [], [], _, H, Γ, rest, _, _, hk => by
    unfold prP
    refine specR_assignI gS (.const 0) 0 (hD _ (by decide)) rfl ?_
    exact hk H _ 0 (List.prefix_refl _) get_cons_eq rfl (get_cons_ne (by decide))
  | (a, b) :: L, (ea, eb) :: E, ⟨⟨ha, hc⟩, hL⟩, H, Γ, rest, hr, hb, hk => by
    unfold prP
    refine specR_prPI hok hD L E hL H Γ _ hr hb (fun H1 Γ1 w hp1 hw hl hkp => ?_)
    refine specR_ldRI (C := ctxH C H1) (hr.mono hp1) (by rw [hkp]; exact hb) gX (hD _ (by decide)) a
      (List.getElem?_eq_some_iff.mp ha).1 ?_
    refine specR_ldRI (C := ctxH C H1) (hr.mono hp1) (by rw [get_cons_ne (by decide), hkp]; exact hb) gY (hD _ (by decide)) b
      (List.getElem?_eq_some_iff.mp hc).1 ?_
    rw [ha.getD, hc.getD]
    refine specR_alloc3I (ctxOK_H hok H1) gZ (vv gX) (vv gY) (vv gS) (Enc.idxW ea) (Enc.idxW eb) w (hD _ (by decide))
      (fun _ => by rw [sev_vv, get_cons_ne (by decide), get_cons_ne (by decide), get_cons_eq])
      (fun _ => by rw [sev_vv, get_cons_ne (by decide), get_cons_eq])
      (fun _ => by rw [sev_vv, get_cons_ne (by decide), get_cons_ne (by decide), get_cons_ne (by decide)]; exact hw)
      (fun H3 ws hp3 hws => ?_)
    obtain ⟨g0, g1, g2⟩ := img3_get H3 ws (Enc.idxW ea) (Enc.idxW eb) w hws
    have h4 := img3_prefix H3 ws (Enc.idxW ea) (Enc.idxW eb) w hws
    have hp23 : H1 <+: _ := (hp3 : H1 <+: H3).trans h4
    refine specR_assignI gS (vv gZ) (cellA C H3.length) (hD _ (by decide)) (by rw [sev_vv, get_cons_eq]; rfl) ?_
    exact hk _ _ _ (hp1.trans hp23) get_cons_eq ⟨H3.length, w, rfl, g0, g1, g2, pairList_mono hp23 E w hl⟩
      (by rw [get_cons_ne (by decide), get_cons_ne (by decide), get_cons_ne (by decide), get_cons_ne (by decide)]; exact hkp)

end

/-! ## The function -/

/-- Store the parameters into the registers from `i` on. -/
def insP : Nat → List MlS → ProgHOL 64 → ProgHOL 64
  | _, [], rest => rest
  | i, p :: ps, rest => .seq (.store (rgE i) (vv p)) (insP (i + 1) ps rest)

/-- The builder of generator `g` with parameters `ps`; `out` returns its answer. -/
def bldBody {α : Type} (C : Ctx) (ps : List MlS) (g : G α) (out : α → ProgHOL 64) : ProgHOL 64 :=
  let r := g ps.length
  prologue bL (allocP C gB (.const (BitVec.ofNat 64 (8 * (ps.length + r.2.length))))
    (insP 0 ps (opsP C ps.length r.2 (out r.1))))

def outE (r : Nat) : ProgHOL 64 := ldRg gX r (.return (vv gX))
def outS (C : Ctx) (L : List StR) : ProgHOL 64 := stP C L (.return (vv gS))
def outP (C : Ctx) (L : List (Nat × Nat)) : ProgHOL 64 := prP C L (.return (vv gS))

section
variable {σ : Type}

def PostST (C : Ctx) (L : List (List EIdx × EIdx)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ StList C.HB H' w L ∧ SR (ctxH C H') s' st

theorem postST_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostST C a w s' st → PostST C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem specR_insPI {β : Type} {C : Ctx} (hok : CtxOK C) {D : List MlS} {H0 : List (BitVec 64)} {o N : Nat}
    (ho0 : H0.length ≤ o) {s : AState} {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} {Γ : Env}
    (hb : Γ.get gB = some (cellA C o)) {rest : ProgHOL 64} :
    ∀ (ps : List MlS) (es rg : List EIdx) (H : List (BitVec 64)), H0 <+: H → RegsAt H o N rg →
      ps.length = es.length → rg.length + es.length ≤ N →
      (∀ i (h : i < ps.length) (h' : i < es.length), Γ.get ps[i] = some (Enc.idxW es[i])) →
      (∀ H', H0 <+: H' → RegsAt H' o N (rg ++ es) → SpecR (Inv (ctxH C H') s Γ [] D) rest s K R) →
      SpecR (Inv (ctxH C H) s Γ [] D) (insP rg.length ps rest) s K R
  | [], [], rg, H, h0, hr, _, _, _, hk => hk H h0 (by simpa using hr)
  | p :: ps, e :: es, rg, H, h0, hr, hl, hN, hg, hk => by
    simp only [List.length_cons] at hN
    unfold insP
    refine specR_heapStoreI (C := ctxH C H) (ctxOK_H hok _) (rgE rg.length) (vv p) (o + rg.length)
      (by show o + rg.length < H.length; have := hr.1; omega) (Enc.idxW e) (by
        simp only [rgE, sev, sev_vv, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        exact congrArg some (cellA_add_ofNat C o rg.length)) (by rw [sev_vv]; exact hg 0 (by simp) (by simp)) ?_
    have e1 : rg.length + 1 = (rg ++ [e]).length := by simp
    rw [e1]
    refine specR_insPI hok ho0 hb ps es (rg ++ [e]) _ (prefix_set_ge h0 _ (by omega) _) (hr.push (by omega) e)
      (by simpa using hl) (by simp; omega) (fun i h h' => ?_) (fun H' h1 h2 => hk H' h1 (by simpa using h2))
    have := hg (i + 1) (by simp; omega) (by simp; omega)
    simpa using this

/-- **A builder's spec from its generator's simulation.** -/
theorem bld_spec {α β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : GenCodes C)
    (ps : List MlS) (es : List EIdx) (hl : ps.length = es.length) (g : G α) (out : α → ProgHOL 64) (m : AM β)
    {Q : List EIdx → α → β → Prop} (hsim : Sim C.pins es g m Q)
    (hops : opsOK ps.length (g ps.length).2 = true) (hN : 8 * (ps.length + (g ps.length).2.length) < 2 ^ 64)
    (hnone : ∀ x, x ∈ bL → (ctxEnv C ++ ps.zip (es.map Enc.idxW)).get x = none)
    (hps : ∀ i (h : i < ps.length) (h' : i < es.length),
      (ctxEnv C ++ ps.zip (es.map Enc.idxW)).get ps[i] = some (Enc.idxW es[i]))
    (hpb : ∀ p, p ∈ ps → p ≠ gB) (s : AState) (R : β → BitVec 64 → AState → PState σ → Prop)
    (hR : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)), R a w s' st → R a w s' { st with locals := L })
    (hout : ∀ (H' : List (BitVec 64)) (rg' : List EIdx) (s' : AState) (Γ' : Env) (b : β) (o : Nat), C.H <+: H' →
      RegsAt H' o (ps.length + (g ps.length).2.length) rg' → Γ'.get gB = some (cellA C o) →
      Q rg' (g ps.length).1 b →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ bL)) (out (g ps.length).1) s' (pure b) R) :
    SpecR (Pre C s (ps.zip (es.map Enc.idxW))) (bldBody C ps g out) s m R := by
  unfold bldBody
  refine specR_prologue hR hnone ?_
  refine specR_atEntry (fun t0 ht0 => ?_)
  have hpin : s.pins = C.pins := ht0.sr.pins
  have hD : ∀ x, x ∈ bL → x ∈ ctxLocals ++ bL := fun x hx => List.mem_append_right _ hx
  refine specR_allocI (C := C) gB _ (ps.length + (g ps.length).2.length) hN (hD _ (by decide)) (fun _ => rfl)
    (fun H1 ws hp1 hws _ => ?_)
  have hr0 : RegsAt (H1 ++ ws) H1.length (ps.length + (g ps.length).2.length) [] :=
    ⟨by simp [hws], fun i e h => absurd h (by simp)⟩
  refine specR_insPI hok (Nat.le_refl _) (get_cons_eq) ps es [] (H1 ++ ws) (List.prefix_append _ _) hr0 hl
    (by simp; omega) (fun i h h' => ?_) (fun H2 h2 hr2 => ?_)
  · rw [get_cons_ne (hpb _ (List.getElem_mem h))]; exact hps i h h'
  simp only [List.nil_append] at hr2
  rw [hl] at hops ⊢
  refine specR_opsI ra hok hc (fun x hx => hD x (by revert x; decide)) (Nat.le_refl _) _ es H2 s _ m h2
    (by rw [hl] at hr2; exact hr2) get_cons_eq (Nat.le_refl _) hops (fun H3 rg' s' Γ' h3 hr3 hrun hf => ?_)
  obtain ⟨b, hb, _, _, _, hq⟩ := hsim s rg' s' hpin hrun
  refine specR_congr (m' := pure b) hb ?_
  have := hout H3 rg' s' Γ' b H1.length ((hp1 : C.H <+: H1).trans h3) (by rw [hl]; exact hr3)
    (by rw [opL_get hf]; exact get_cons_eq) (by rw [hl]; exact hq)
  rw [hl] at this; exact this

end

end ConPanqueque.T.Decl.Gen
