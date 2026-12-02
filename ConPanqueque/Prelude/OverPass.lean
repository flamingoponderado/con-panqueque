import ConPanqueque.Prelude.BlkEq

/-! # The override pass: the stream's own copy of each prelude declaration moves into its slot

The registry at `kRB` holds the stream's records `Q` (the first `nq = kNQ`) and then the prelude's
`P` (`np` records).  `overP` builds a second registry at `kRA + 8·4096`, the way con-leche's `frontOf`
prepares the stream:

1. its slots `np + k` (`k < nq`) are cleared: they hold the marks of the stream records moved so far;
2. for each prelude record `j`, in order (`frontBody`): its key (`keyP`, hanging on an empty block), then
   the first unmarked stream record declaring the key (`declP`: a value record's name, any member's
   name of a block) is marked and its pointer goes into slot `j` (`pickBody`); if there is none, the
   prelude record's own pointer does;
3. the unmarked stream records are appended after the `np` prelude slots, in order (`restBody`; the
   slot written never lies above the mark read);
4. `kRB` points at the second registry.

`overP_spec`: the continuation runs with the second registry holding `frontW P Q` (front, then rest:
con-leche's `frontSpec` on handles, by `frontW_idx`) and every prelude record keyed (`KeyW`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The stream's record count, saved before the prelude's parse. -/
def kNQ := ofString "knq"

/-- Clear mark `k` (slot `np + k` of the second registry). -/
def clearBody : ProgHOL 64 :=
  .seq (.assign .local ovT (.op .add [vv ovNP, vv ovK]))
  (.seq (.store (slotE ovR2 ovT 1) (.const 0))
    (.assign .local ovK (.op .add [vv ovK, .const 1])))

/-- Stream record `k` against the key in `ovKey`: the first unmarked one declaring it is taken
(`ovD`, `ovDrop := 1`) and marked. -/
def pickBody : ProgHOL 64 :=
  .seq (.assign .local ovT (.op .add [vv ovNP, vv ovK]))
  (.seq (.assign .local ovA (.load .one (slotE ovR2 ovT 1)))
  (.seq (.ite (.cmp .equal (vv ovDrop) (.const 0))
      (.ite (.cmp .equal (vv ovA) (.const 0))
        (.seq (.assign .local ovX (.load .one (slotE kRB ovK 1)))
        (.seq declP
          (.ite (.cmp .equal (vv ovFL) (.const 0)) .skip
            (.seq (.assign .local ovD (vv ovX))
            (.seq (.assign .local ovDrop (.const 1))
              (.store (slotE ovR2 ovT 1) (.const 1)))))))
        .skip)
      .skip)
    (.assign .local ovK (.op .add [vv ovK, .const 1]))))

/-- Prelude record `j`'s slot: the first unmarked stream record declaring its key, else itself. -/
def frontBody : ProgHOL 64 :=
  .seq (.assign .local ovT (.op .add [vv kNQ, vv ovJ]))
  (.seq (.assign .local ovP (.load .one (slotE kRB ovT 1)))
  (.seq keyP
  (.seq (.assign .local ovD (vv ovP))
  (.seq (.assign .local ovDrop (.const 0))
  (.seq (.assign .local ovK (.const 0))
  (.seq (.while (.cmp .lower (vv ovK) (vv kNQ)) pickBody)
  (.seq (.store (slotE ovR2 ovJ 1) (vv ovD))
    (.assign .local ovJ (.op .add [vv ovJ, .const 1])))))))))

/-- Stream record `k`, appended unless marked. -/
def restBody : ProgHOL 64 :=
  .seq (.assign .local ovT (.op .add [vv ovNP, vv ovK]))
  (.seq (.assign .local ovA (.load .one (slotE ovR2 ovT 1)))
  (.seq (.ite (.cmp .equal (vv ovA) (.const 0))
      (.seq (.assign .local ovX (.load .one (slotE kRB ovK 1)))
      (.seq (.assign .local ovT (.op .add [vv ovNP, vv ovW]))
      (.seq (.store (slotE ovR2 ovT 1) (vv ovX))
        (.assign .local ovW (.op .add [vv ovW, .const 1])))))
      .skip)
    (.assign .local ovK (.op .add [vv ovK, .const 1]))))

/-- **The override pass.** -/
def overP (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local ovN (.load .one (vv kRB)))
  (.seq (.assign .local ovNP (.op .sub [vv ovN, vv kNQ]))
  (.seq (.assign .local ovR2 (offE kRA 4096))
  (.seq (.assign .local ovK (.const 0))
  (.seq (.while (.cmp .lower (vv ovK) (vv kNQ)) clearBody)
  (.seq (.assign .local ovJ (.const 0))
  (.seq (.while (.cmp .lower (vv ovJ) (vv ovNP)) frontBody)
  (.seq (.assign .local ovK (.const 0))
  (.seq (.assign .local ovW (.const 0))
  (.seq (.while (.cmp .lower (vv ovK) (vv kNQ)) restBody)
  (.seq (.assign .local ovT (.op .add [vv ovNP, vv ovW]))
  (.seq (.store (vv ovR2) (vv ovT))
  (.seq (.assign .local kRB (vv ovR2)) rest))))))))))))

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

@[simp] theorem cellA_ctxH (C : Ctx) (H : List (BitVec 64)) (j : Nat) : cellA (ctxH C H) j = cellA C j := rfl

/-- The values the pass keeps fixed. -/
structure OvFix (C : Ctx) (rb nq np r2 : Nat) (Γ : Env) : Prop where
  rb : Γ.get kRB = some (cellA C rb)
  nq : Γ.get kNQ = some (BitVec.ofNat 64 nq)
  np : Γ.get ovNP = some (BitVec.ofNat 64 np)
  r2 : Γ.get ovR2 = some (cellA C r2)

theorem ovFix_agree {C : Ctx} {rb nq np r2 : Nat} {Γ Γ' : Env} (h : OvFix C rb nq np r2 Γ)
    (hag : ∀ y, y = kRB ∨ y = kNQ ∨ y = ovNP ∨ y = ovR2 → Γ'.get y = Γ.get y) : OvFix C rb nq np r2 Γ' :=
  ⟨by rw [hag _ (Or.inl rfl)]; exact h.rb, by rw [hag _ (Or.inr (Or.inl rfl))]; exact h.nq,
    by rw [hag _ (Or.inr (Or.inr (Or.inl rfl)))]; exact h.np, by rw [hag _ (Or.inr (Or.inr (Or.inr rfl)))]; exact h.r2⟩

theorem ovFix_cons {C : Ctx} {rb nq np r2 : Nat} {Γ : Env} (h : OvFix C rb nq np r2 Γ) (x : MlS)
    (hx : x ≠ kRB ∧ x ≠ kNQ ∧ x ≠ ovNP ∧ x ≠ ovR2) (v : BitVec 64) : OvFix C rb nq np r2 ((x, v) :: Γ) :=
  ovFix_agree h (fun y hy => by
    rcases hy with rfl | rfl | rfl | rfl
    · exact get_cons_ne _ _ _ _ (Ne.symm hx.1)
    · exact get_cons_ne _ _ _ _ (Ne.symm hx.2.1)
    · exact get_cons_ne _ _ _ _ (Ne.symm hx.2.2.1)
    · exact get_cons_ne _ _ _ _ (Ne.symm hx.2.2.2))

theorem ovFix_ctxH {C : Ctx} {rb nq np r2 : Nat} {Γ : Env} (h : OvFix C rb nq np r2 Γ) (H : List (BitVec 64)) :
    OvFix (ctxH C H) rb nq np r2 Γ := ⟨h.rb, h.nq, h.np, h.r2⟩

theorem ovFix_of_ctxH {C : Ctx} {H : List (BitVec 64)} {rb nq np r2 : Nat} {Γ : Env}
    (h : OvFix (ctxH C H) rb nq np r2 Γ) : OvFix C rb nq np r2 Γ := ⟨h.rb, h.nq, h.np, h.r2⟩

theorem sev_addV (Γ : Env) (x y : MlS) (a b : Nat) (hx : Γ.get x = some (BitVec.ofNat 64 a))
    (hy : Γ.get y = some (BitVec.ofNat 64 b)) : sev Γ (.op .add [vv x, vv y]) = some (BitVec.ofNat 64 (a + b)) := by
  simp only [sev, vv, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [ConPanqueque.Code.addr_add]

/-- The registry is unchanged where the pass does not write. -/
theorem declsRel_agree {C : Ctx} {F rb capD a b : Nat} {H H' : List (BitVec 64)} {decls : Array IDeclaration}
    (h : DeclsRel C F rb capD H decls) (ha : Agree a b H H') (hrb : rb + 1 + capD ≤ a) (hbF : b ≤ F) :
    DeclsRel C F rb capD H' decls := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [ha.2 _ (Or.inl (by omega))]; exact h1, h2, h3, by rw [ha.1]; exact h4, fun k hk => ?_⟩
  obtain ⟨o, ho, hr⟩ := h5 k hk
  exact ⟨o, by rw [ha.2 _ (Or.inl (by omega))]; exact ho, recEnc_keeps hr (agree_keeps ha hbF)⟩

theorem agree_mono {a b a' b' : Nat} {H H' : List (BitVec 64)} (h : Agree a b H H') (ha : a' ≤ a) (hb : b ≤ b') :
    Agree a' b' H H' := ⟨h.1, fun c hc => h.2 c (by omega)⟩

theorem bw_mark0 {b : Bool} (h : bw (b = true) = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem bw_mark1 {b : Bool} (h : bw (b = true) ≠ 0) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem ite10_bw {b : Bool} (h : (if bw (b = true) = BitVec.ofNat 64 0 then (1 : BitVec 64) else 0) ≠ 0) : b = false :=
  bw_mark0 (ite10_ne h)

theorem ite10_bw' {b : Bool} (h : (if bw (b = true) = BitVec.ofNat 64 0 then (1 : BitVec 64) else 0) = 0) : b = true :=
  bw_mark1 (ite10_eq h)

/-- The stream's records, by index. -/
def qOf (decls : Array IDeclaration) : Nat → IDeclaration := fun k => decls[k]!

/-- The prelude's records, by index (from `nq`). -/
def pOf (decls : Array IDeclaration) (nq : Nat) : Nat → IDeclaration := fun j => decls[nq + j]!

theorem find_range_succ (g : Nat → Bool) (i : Nat) :
    (List.range (i + 1)).find? g = ((List.range i).find? g).or (if g i then some i else none) := by
  rw [List.range_succ, List.find?_append]
  congr 1
  simp only [List.find?_cons, List.find?_nil]
  split <;> simp_all

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The clearing loop: every mark slot `np + k` (`k < nq`) holds `0`. -/
theorem clear_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64)
    (hF : r2 + 1 + capD ≤ F) (Γ0 Γ : Env) (hfix : OvFix C rb nq np r2 Γ)
    (hK : Γ.get ovK = some 0) (hag : ∀ y, y ∉ ovVars → Γ.get y = Γ0.get y) :
    Step (Inv (σ := σ) C s Γ [] D) (.while (.cmp .lower (vv ovK) (vv kNQ)) clearBody)
      (fun t => ∃ H' Γ', Agree (r2 + 1 + np) (r2 + 1 + np + nq) C.H H' ∧
        (∀ k, k < nq → H'[r2 + 1 + np + k]? = some 0) ∧
        OvFix C rb nq np r2 Γ' ∧ (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  have hle : decls.size ≤ capD := hdr.2.1
  have hHF : F ≤ C.H.length := hdr.2.2.2.1
  let I : Ctx → Env → Prop := fun C' Γ' => ∃ H' i, C' = ctxH C H' ∧ i ≤ nq ∧
    Agree (r2 + 1 + np) (r2 + 1 + np + nq) C.H H' ∧ (∀ k, k < i → H'[r2 + 1 + np + k]? = some 0) ∧
    OvFix C rb nq np r2 Γ' ∧ Γ'.get ovK = some (BitVec.ofNat 64 i) ∧ (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y)
  have := step_whileCE (σ := σ) (s := s) (D := D) (.cmp .lower (vv ovK) (vv kNQ)) clearBody I
    (fun C' Γ' => ∃ H', C' = ctxH C H' ∧ Agree (r2 + 1 + np) (r2 + 1 + np + nq) C.H H' ∧
      (∀ k, k < nq → H'[r2 + 1 + np + k]? = some 0) ∧
      OvFix C rb nq np r2 Γ' ∧ (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y))
    C Γ ⟨C.H, 0, (ctxH_self C).symm, Nat.zero_le _, agree_refl _ _ _, fun _ h => absurd h (by omega),
      hfix, hK, hag⟩ ?_
  · intro t ht
    rcases this t ht with hs | ⟨hn, C', Γ', ⟨H', rfl, a, b, c, d⟩, hq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hn, H', Γ', a, b, c, d, hq⟩
  intro C' Γ' ⟨H', i, hC, hi, hA, hz, hfx, gK, hag'⟩
  subst C'
  refine ⟨bw (i < nq), sev_lowerV _ _ _ _ _ gK hfx.nq (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : i = nq := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', rfl, hA, hz, hfx, hag'⟩
  · have hlt := bw_ne0' h1
    have hfx' := ovFix_ctxH hfx H'
    refine step_seq (step_assignI ovT (.op .add [vv ovNP, vv ovK]) _ (hD _ (by simp [ovVars]))
      (sev_addV _ _ _ np i hfx'.np gK)) ?_
    have hfx1 := ovFix_cons hfx' ovT (by decide) (BitVec.ofNat 64 (np + i))
    have hj2 : r2 + 1 + (np + i) < (ctxH C H').H.length := by
      show _ < H'.length; rw [hA.1]; omega
    refine step_seq (T.step_heapStoreI (ctxOK_ctxH hok) (slotE ovR2 ovT 1) (.const 0) (r2 + 1 + (np + i)) hj2 0
      (by rw [sev_slot _ _ ovR2 ovT r2 (np + i) 1 hfx1.r2 (by simp (config := {decide := true}) [T.Env.get_cons]) (by omega)])
      rfl) ?_
    have gK1 : T.Env.get ((ovT, BitVec.ofNat 64 (np + i)) :: Γ') ovK = some (BitVec.ofNat 64 i) := by
      rw [get_cons_ne _ _ _ _ (by decide)]; exact gK
    refine fun t ht => (step_assignI ovK (.op .add [vv ovK, .const 1]) _ (hD _ (by simp [ovVars]))
      (sev_succV _ ovK i gK1) t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, _, _, ⟨H'.set (r2 + 1 + (np + i)) 0, i + 1, rfl,
        by omega, agree_set hA _ (by omega) (by omega) _, fun k hk => ?_,
        ovFix_cons (ovFix_of_ctxH hfx1) _ (by decide) _, (by simp (config := {decide := true}) [T.Env.get_cons]), fun y hy => ?_⟩, hq⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
      · rw [List.getElem?_set, ite_eq_right (by omega)]; exact hz k h
      · subst h; rw [show r2 + 1 + np + k = r2 + 1 + (np + k) by omega,
          List.getElem?_set_self (by rw [hA.1]; omega)]
    · have h0 : y ≠ ovK := fun e => hy (by simp [e, ovVars])
      have h1 : y ≠ ovT := fun e => hy (by simp [e, ovVars])
      simp only [T.Env.get_cons, h0, h1, ite_false]
      exact hag' y hy

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The stream record the pick loop has taken among those below `i`. -/
def pickR (decls : Array IDeclaration) (m : Nat → Bool) (key : NIdx) (i : Nat) : Option Nat :=
  (List.range i).find? (fun k => !m k && declW key (qOf decls k))

theorem pickR_nq (decls : Array IDeclaration) (nq : Nat) (m : Nat → Bool) (key : NIdx) :
    pickR decls m key nq = firstUn (qOf decls) nq m key := rfl

/-- The pick loop's state after the stream records below `i`: the marks, the taken flag, the record
in `ovD`. -/
structure PickSt (C : Ctx) (F nq np r2 : Nat) (decls : Array IDeclaration) (m : Nat → Bool) (key : NIdx)
    (pj : IDeclaration) (H0 H' : List (BitVec 64)) (Γ' : Env) (i : Nat) : Prop where
  agree : Agree (r2 + 1 + np) (r2 + 1 + np + nq) H0 H'
  marks : ∀ k, k < nq → H'[r2 + 1 + np + k]? = some (bw (markO m (pickR decls m key i) k = true))
  drop : Γ'.get ovDrop = some (bw ((pickR decls m key i).isSome = true))
  dval : ∃ o, Γ'.get ovD = some (cellA C o) ∧ RecEnc C F C.H o (((pickR decls m key i).map (qOf decls)).getD pj)

theorem pickSt_congr {C : Ctx} {F nq np r2 : Nat} {decls : Array IDeclaration} {m : Nat → Bool} {key : NIdx}
    {pj : IDeclaration} {H0 H' : List (BitVec 64)} {Γ' : Env} {i i' : Nat}
    (h : PickSt C F nq np r2 decls m key pj H0 H' Γ' i) (e : pickR decls m key i' = pickR decls m key i) :
    PickSt C F nq np r2 decls m key pj H0 H' Γ' i' :=
  ⟨h.agree, fun k hk => by rw [e]; exact h.marks k hk, by rw [e]; exact h.drop, by rw [e]; exact h.dval⟩

theorem pickSt_env {C : Ctx} {F nq np r2 : Nat} {decls : Array IDeclaration} {m : Nat → Bool} {key : NIdx}
    {pj : IDeclaration} {H0 H' : List (BitVec 64)} {Γ' Γ'' : Env} {i : Nat}
    (h : PickSt C F nq np r2 decls m key pj H0 H' Γ' i) (gD : Γ''.get ovD = Γ'.get ovD)
    (gDr : Γ''.get ovDrop = Γ'.get ovDrop) : PickSt C F nq np r2 decls m key pj H0 H' Γ'' i :=
  ⟨h.agree, h.marks, by rw [gDr]; exact h.drop, by rw [gD]; exact h.dval⟩

def pickMods : List MlS := [ovT, ovA, ovX, ovD, ovDrop] ++ declMods

/-- One step of the pick loop. -/
theorem pickBody_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hrb : rb + 1 + capD ≤ r2)
    (hF : r2 + 1 + capD ≤ F) {m : Nat → Bool} {key : NIdx} {pj : IDeclaration} {H0 : List (BitVec 64)}
    (hA0 : Agree r2 (r2 + 1 + capD) C.H H0)
    (i : Nat) (hi : i < nq) (H' : List (BitVec 64)) (Γ : Env) (hP : PickSt C F nq np r2 decls m key pj H0 H' Γ i)
    (hfix : OvFix C rb nq np r2 Γ) (hK : Γ.get ovK = some (BitVec.ofNat 64 i))
    (hKey : Γ.get ovKey = some (Enc.idxW key)) :
    Step (Inv (σ := σ) (ctxH C H') s Γ [] D) pickBody (fun t => ∃ H'' Γ',
      PickSt C F nq np r2 decls m key pj H0 H'' Γ' (i + 1) ∧ Γ'.get ovK = some (BitVec.ofNat 64 (i + 1)) ∧
      (∀ y, y ∉ ovK :: pickMods → Γ'.get y = Γ.get y) ∧ Inv (ctxH C H'') s Γ' [] D t) := by
  have hle : decls.size ≤ capD := hdr.2.1
  have hHF : F ≤ C.H.length := hdr.2.2.2.1
  have hA : Agree r2 (r2 + 1 + capD) C.H H' := agree_trans hA0 (agree_mono hP.agree (by omega) (by omega))
  have hfx' := ovFix_ctxH hfix H'
  let r := pickR decls m key i
  let g : Nat → Bool := fun k => !m k && declW key (qOf decls k)
  have hsucc : pickR decls m key (i + 1) = r.or (if g i then some i else none) := find_range_succ g i
  refine step_seq (step_assignI ovT (.op .add [vv ovNP, vv ovK]) _ (hD _ (by simp [ovVars]))
    (sev_addV _ _ _ np i hfx'.np hK)) ?_
  have hfx1 := ovFix_cons hfx' ovT (by decide) (BitVec.ofNat 64 (np + i))
  have hslot : sev ((ovT, BitVec.ofNat 64 (np + i)) :: Γ) (slotE ovR2 ovT 1) = some (cellA (ctxH C H') (r2 + 1 + (np + i))) := by
    rw [sev_slot _ _ ovR2 ovT r2 (np + i) 1 hfx1.r2 (by simp (config := {decide := true}) [T.Env.get_cons]) (by omega)]
  have hmk : (ctxH C H').H[r2 + 1 + (np + i)]? = some (bw (markO m r i = true)) := by
    show H'[_]? = _; rw [show r2 + 1 + (np + i) = r2 + 1 + np + i by omega]; exact hP.marks i hi
  refine step_seq (step_loadW ovA (slotE ovR2 ovT 1) _ _ hmk (hD _ (by simp [ovVars])) hslot) ?_
  let Γ2 : Env := (ovA, bw (markO m r i = true)) :: (ovT, BitVec.ofNat 64 (np + i)) :: Γ
  have g2 : ∀ y, y ≠ ovA → y ≠ ovT → Γ2.get y = Γ.get y := by
    intro y h1 h2; simp only [Γ2, T.Env.get_cons, h1, h2, ite_false]
  have hfx2 : OvFix (ctxH C H') rb nq np r2 Γ2 := ovFix_cons hfx1 _ (by decide) _
  have gDrop2 : Γ2.get ovDrop = some (bw (r.isSome = true)) := by rw [g2 _ (by decide) (by decide)]; exact hP.drop
  have gA2 : Γ2.get ovA = some (bw (markO m r i = true)) := by simp (config := {decide := true}) [Γ2, T.Env.get_cons]
  have gK2 : Γ2.get ovK = some (BitVec.ofNat 64 i) := by rw [g2 _ (by decide) (by decide)]; exact hK
  have hP2 : PickSt C F nq np r2 decls m key pj H0 H' Γ2 i :=
    pickSt_env hP (g2 _ (by decide) (by decide)) (g2 _ (by decide) (by decide))
  have f2 : ∀ y, y ∉ ovK :: pickMods → Γ2.get y = Γ.get y := fun y hy =>
    g2 y (fun e => hy (by simp [e, pickMods])) (fun e => hy (by simp [e, pickMods]))
  -- the pick, then the counter
  refine step_seq (Q := fun t => ∃ H'' Γ', PickSt C F nq np r2 decls m key pj H0 H'' Γ' (i + 1) ∧
      Γ'.get ovK = some (BitVec.ofNat 64 i) ∧ OvFix C rb nq np r2 Γ' ∧
      (∀ y, y ∉ ovK :: pickMods → Γ'.get y = Γ.get y) ∧ Inv (ctxH C H'') s Γ' [] D t) ?_ ?_
  · refine step_ifI _ _ (sev_eqC _ ovDrop 0 _ gDrop2) (fun h0 => ?_) (fun h0 => ?_)
    · -- nothing taken yet
      have hr : r = none := by
        have := ite10_bw h0
        cases e : r with
        | none => rfl
        | some x => rw [e] at this; cases this
      refine step_ifI _ _ (sev_eqC _ ovA 0 _ gA2) (fun h1 => ?_) (fun h1 => ?_)
      · -- unmarked: does it declare the key?
        have hmi : m i = false := by
          have := ite10_bw h1; simpa [markO, hr] using this
        obtain ⟨o, ho, hro⟩ := regAt hdr i (by omega)
        have ho' : (ctxH C H').H[rb + 1 + i]? = some (cellA C o) := by
          show H'[_]? = _; rw [hA.2 _ (Or.inl (by omega))]; exact ho
        refine step_seq (step_loadW ovX (slotE kRB ovK 1) _ _ ho' (hD _ (by simp [ovVars]))
          (by rw [sev_slot _ _ kRB ovK rb i 1 hfx2.rb gK2 (by omega)])) ?_
        have hro' : RecEnc (ctxH C H') F (ctxH C H').H o decls[i] := recEnc_keeps hro (agree_keeps hA hF)
        refine step_cont (declP_step hD hro' (by simp (config := {decide := true}) [T.Env.get_cons]) key
          (by rw [get_cons_ne _ _ _ _ (by decide), g2 _ (by decide) (by decide)]; exact hKey))
          (fun t ⟨Γ3, gF, hag3, ht3⟩ => step_here ?_ ht3)
        have g3 : ∀ y, y ∉ declMods → y ≠ ovX → Γ3.get y = Γ2.get y := fun y h1 h2 => by
          rw [hag3 y h1, get_cons_ne _ _ _ _ h2]
        have hq : qOf decls i = decls[i] := getElem!_pos decls i (by omega)
        have f3 : ∀ y, y ∉ ovK :: pickMods → Γ3.get y = Γ.get y := fun y hy =>
          (g3 y (fun h => hy (by simp [pickMods, h])) (fun e => hy (by simp [e, pickMods]))).trans (f2 y hy)
        have hfx3 : OvFix C rb nq np r2 Γ3 := ovFix_of_ctxH (ovFix_agree hfx2 (fun y hy => by
          rcases hy with rfl | rfl | rfl | rfl <;> exact g3 _ (by decide) (by decide)))
        have gK3 : Γ3.get ovK = some (BitVec.ofNat 64 i) := by rw [g3 _ (by decide) (by decide)]; exact gK2
        refine step_ifI _ _ (sev_eqC _ ovFL 0 _ gF) (fun h2 => ?_) (fun h2 => ?_)
        · -- it does not: nothing taken
          have hc : decls[i].names.contains key = false := by
            cases e : decls[i].names.contains key
            · rfl
            · rw [e] at h2; exact absurd (ite10_ne h2) (by decide)
          have he : pickR decls m key (i + 1) = r := by
            rw [hsucc, hr]; simp [g, hmi, declW, hq]; simpa using hc
          refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq'⟩ => ⟨hn, H', Γ3, ?_, gK3, hfx3, f3, hq'⟩)
          exact pickSt_congr (pickSt_env hP2 (g3 _ (by decide) (by decide)) (g3 _ (by decide) (by decide))) he
        · -- it does: taken and marked
          have hc : decls[i].names.contains key = true := by
            cases e : decls[i].names.contains key
            · rw [e] at h2; exact absurd h2 (by decide)
            · rfl
          have he : pickR decls m key (i + 1) = some i := by
            rw [hsucc, hr]; simp [g, hmi, declW, hq]; simpa using hc
          have gX3 : Γ3.get ovX = some (cellA C o) := by
            rw [hag3 _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]
          refine step_seq (step_assignI ovD (vv ovX) _ (hD _ (by simp [ovVars])) (by simpa [sev, vv] using gX3)) ?_
          refine step_seq (step_assignI ovDrop (.const 1) 1 (hD _ (by simp [ovVars])) rfl) ?_
          have hj2 : r2 + 1 + (np + i) < (ctxH C H').H.length := by
            show _ < H'.length; rw [hA.1]; omega
          have hT4 : T.Env.get ((ovDrop, 1) :: (ovD, cellA C o) :: Γ3) ovT = some (BitVec.ofNat 64 (np + i)) := by
            rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), g3 _ (by decide) (by decide)]
            simp (config := {decide := true}) [Γ2, T.Env.get_cons]
          have hR4 : T.Env.get ((ovDrop, 1) :: (ovD, cellA C o) :: Γ3) ovR2 = some (cellA (ctxH C H') r2) := by
            rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact (ovFix_ctxH hfx3 H').r2
          refine fun t ht => (T.step_heapStoreI (ctxOK_ctxH hok) (slotE ovR2 ovT 1) (.const 1) (r2 + 1 + (np + i)) hj2 1
            (by rw [sev_slot _ _ ovR2 ovT r2 (np + i) 1 hR4 hT4 (by omega)]) rfl t ht).imp id (fun ⟨hn, hq'⟩ =>
              ⟨hn, H'.set (r2 + 1 + (np + i)) 1, _, ⟨?_, fun k hk => ?_, ?_, ?_⟩,
                by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gK3,
                ovFix_cons (ovFix_cons hfx3 _ (by decide) _) _ (by decide) _, fun y hy => ?_, hq'⟩)
          · exact agree_set hP.agree _ (by omega) (by omega) _
          · rw [he]
            by_cases hki : k = i
            · subst hki
              rw [show r2 + 1 + np + k = r2 + 1 + (np + k) by omega, List.getElem?_set_self (by rw [hA.1]; omega)]
              simp [markO, bw]
            · have hr' : pickR decls m key i = none := hr
              rw [List.getElem?_set, ite_eq_right (by omega), hP.marks k hk, hr']
              simp [markO, Ne.symm hki]
          · rw [he]; simp (config := {decide := true}) [T.Env.get_cons, bw]
          · rw [he]; exact ⟨o, by simp (config := {decide := true}) [T.Env.get_cons], by simpa [hq] using hro⟩
          · have h1 : y ≠ ovDrop := fun e => hy (by simp [e, pickMods])
            have h2 : y ≠ ovD := fun e => hy (by simp [e, pickMods])
            simp only [T.Env.get_cons, h1, h2, ite_false]; exact f3 y hy
      · -- marked: skipped
        have hmi : m i = true := by
          have := ite10_bw' h1; simpa [markO, hr] using this
        have he : pickR decls m key (i + 1) = r := by
          rw [hsucc, hr]; simp [g, hmi]
        refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq'⟩ =>
          ⟨hn, H', Γ2, pickSt_congr hP2 he, gK2, ovFix_of_ctxH hfx2, f2, hq'⟩)
    · -- already taken
      have hr : r.isSome = true := ite10_bw' h0
      have he : pickR decls m key (i + 1) = r := by
        rw [hsucc]; cases e : r with
        | none => rw [e] at hr; cases hr
        | some x => rfl
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq'⟩ =>
        ⟨hn, H', Γ2, pickSt_congr hP2 he, gK2, ovFix_of_ctxH hfx2, f2, hq'⟩)
  · intro t ⟨H'', Γ3, hP3, gK3, hfx3, f3, ht3⟩
    refine (step_assignI ovK (.op .add [vv ovK, .const 1]) _ (hD _ (by simp [ovVars])) (sev_succV _ ovK i gK3)
      t ht3).imp id (fun ⟨hn, hq⟩ => ⟨hn, H'', _, pickSt_env hP3 (get_cons_ne _ _ _ _ (by decide))
        (get_cons_ne _ _ _ _ (by decide)), by simp (config := {decide := true}) [T.Env.get_cons], fun y hy => ?_, hq⟩)
    have : y ≠ ovK := fun e => hy (by simp [e])
    rw [get_cons_ne _ _ _ _ this]; exact f3 y hy

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The pick loop: the first unmarked stream record declaring the key is taken. -/
theorem pick_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hrb : rb + 1 + capD ≤ r2)
    (hF : r2 + 1 + capD ≤ F) {m : Nat → Bool} {key : NIdx} {pj : IDeclaration} {H0 : List (BitVec 64)}
    (hA0 : Agree r2 (r2 + 1 + capD) C.H H0) (Γ : Env) (hP : PickSt C F nq np r2 decls m key pj H0 H0 Γ 0)
    (hfix : OvFix C rb nq np r2 Γ) (hK : Γ.get ovK = some 0) (hKey : Γ.get ovKey = some (Enc.idxW key)) :
    Step (Inv (σ := σ) (ctxH C H0) s Γ [] D) (.while (.cmp .lower (vv ovK) (vv kNQ)) pickBody)
      (fun t => ∃ H' Γ', PickSt C F nq np r2 decls m key pj H0 H' Γ' nq ∧ OvFix C rb nq np r2 Γ' ∧
        (∀ y, y ∉ ovK :: pickMods → Γ'.get y = Γ.get y) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  have hle : decls.size ≤ capD := hdr.2.1
  let I : Ctx → Env → Prop := fun C' Γ' => ∃ H' i, C' = ctxH C H' ∧ i ≤ nq ∧
    PickSt C F nq np r2 decls m key pj H0 H' Γ' i ∧ OvFix C rb nq np r2 Γ' ∧
    Γ'.get ovK = some (BitVec.ofNat 64 i) ∧ (∀ y, y ∉ ovK :: pickMods → Γ'.get y = Γ.get y)
  have := step_whileCE (σ := σ) (s := s) (D := D) (.cmp .lower (vv ovK) (vv kNQ)) pickBody I
    (fun C' Γ' => ∃ H', C' = ctxH C H' ∧ PickSt C F nq np r2 decls m key pj H0 H' Γ' nq ∧
      OvFix C rb nq np r2 Γ' ∧ (∀ y, y ∉ ovK :: pickMods → Γ'.get y = Γ.get y))
    (ctxH C H0) Γ ⟨H0, 0, rfl, Nat.zero_le _, hP, hfix, hK, fun _ _ => rfl⟩ ?_
  · intro t ht
    rcases this t ht with hs | ⟨hn, C', Γ', ⟨H', rfl, a, b, c⟩, hq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hn, H', Γ', a, b, c, hq⟩
  intro C' Γ' ⟨H', i, hC, hi, hPi, hfx, gK, hag'⟩
  subst C'
  refine ⟨bw (i < nq), sev_lowerV _ _ _ _ _ gK hfx.nq (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : i = nq := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', rfl, hPi, hfx, hag'⟩
  · have hlt := bw_ne0' h1
    have hKey' : Γ'.get ovKey = some (Enc.idxW key) := by rw [hag' _ (by decide)]; exact hKey
    exact fun t ht => (pickBody_step hok hD hdr hsz hcap hrb hF hA0 i hlt H' Γ' hPi hfx gK hKey' t ht).imp id
      (fun ⟨hn, H'', Γ'', a, b, c, hq⟩ => ⟨hn, _, Γ'', ⟨H'', i + 1, rfl, by omega, a,
        ovFix_agree hfx (fun y hy => by rcases hy with rfl | rfl | rfl | rfl <;> exact c _ (by decide)), b,
        fun y hy => (c y hy).trans (hag' y hy)⟩, hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The front loop's invariant after the prelude records below `j`. -/
structure FrontInv (C : Ctx) (F rb capD nq np r2 : Nat) (decls : Array IDeclaration) (H' : List (BitVec 64))
    (j : Nat) : Prop where
  agree : Agree r2 (r2 + 1 + capD) C.H H'
  front : ∀ j', j' < j → ∃ o, H'[r2 + 1 + j']? = some (cellA C o) ∧
    RecEnc C F C.H o (frontAt (qOf decls) nq (pOf decls nq) j')
  marks : ∀ k, k < nq → H'[r2 + 1 + np + k]? = some (bw (marksAt (qOf decls) nq (pOf decls nq) j k = true))
  key : ∀ j' (hj : nq + j' < decls.size), j' < j → decls[nq + j'].names.head? = some (keyOf decls[nq + j'])

def frontMods : List MlS := [ovT, ovP, ovB, ovO, ovKey, ovK] ++ pickMods

theorem fm_ov : ∀ z ∈ frontMods, z ∈ ovVars := by decide

/-- One step of the front loop: prelude record `j`'s slot. -/
theorem frontBody_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hrb : rb + 1 + capD ≤ r2)
    (hF : r2 + 1 + capD ≤ F) (j : Nat) (hj : j < np) (H' : List (BitVec 64))
    (hI : FrontInv C F rb capD nq np r2 decls H' j) (Γ : Env) (hfix : OvFix C rb nq np r2 Γ)
    (hJ : Γ.get ovJ = some (BitVec.ofNat 64 j)) :
    Step (Inv (σ := σ) (ctxH C H') s Γ [] D) frontBody (fun t => ∃ H'' Γ',
      FrontInv C F rb capD nq np r2 decls H'' (j + 1) ∧ OvFix C rb nq np r2 Γ' ∧
      Γ'.get ovJ = some (BitVec.ofNat 64 (j + 1)) ∧
      (∀ y, y ∉ ovJ :: frontMods → Γ'.get y = Γ.get y) ∧ Inv (ctxH C H'') s Γ' [] D t) := by
  have hle : decls.size ≤ capD := hdr.2.1
  have hHF : F ≤ C.H.length := hdr.2.2.2.1
  have hfx' := ovFix_ctxH hfix H'
  have hA := hI.agree
  refine step_seq (step_assignI ovT (.op .add [vv kNQ, vv ovJ]) _ (hD _ (by simp [ovVars]))
    (sev_addV _ _ _ nq j hfx'.nq hJ)) ?_
  have hfx1 := ovFix_cons hfx' ovT (by decide) (BitVec.ofNat 64 (nq + j))
  obtain ⟨op, hop, hrp⟩ := regAt hdr (nq + j) (by omega)
  have hop' : (ctxH C H').H[rb + 1 + (nq + j)]? = some (cellA C op) := by
    show H'[_]? = _; rw [hA.2 _ (Or.inl (by omega))]; exact hop
  refine step_seq (step_loadW ovP (slotE kRB ovT 1) _ _ hop' (hD _ (by simp [ovVars]))
    (by rw [sev_slot _ _ kRB ovT rb (nq + j) 1 hfx1.rb (by simp (config := {decide := true}) [T.Env.get_cons]) (by omega)])) ?_
  have hrp' : RecEnc (ctxH C H') F (ctxH C H').H op decls[nq + j] := recEnc_keeps hrp (agree_keeps hA hF)
  refine step_cont (keyP_step hD hrp' (by simp (config := {decide := true}) [T.Env.get_cons]))
    (fun t ⟨key, Γ3, hkey3, hag3, gKey, ht3⟩ => step_here ?_ ht3)
  have g3 : ∀ y, y ≠ ovT → y ≠ ovB → y ≠ ovO → y ≠ ovKey → y ≠ ovP → Γ3.get y = Γ.get y := by
    intro y h1 h2 h3 h4 h5
    rw [hag3 y h1 h2 h3 h4]; simp (config := {decide := true}) [T.Env.get_cons, h1, h5]
  have hfx3 : OvFix C rb nq np r2 Γ3 := ovFix_agree hfix (fun y hy => by
    rcases hy with rfl | rfl | rfl | rfl <;> exact g3 _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have gP3 : Γ3.get ovP = some (cellA C op) := by
    rw [hag3 _ (by decide) (by decide) (by decide) (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]
  have gJ3 : Γ3.get ovJ = some (BitVec.ofNat 64 j) := by
    rw [g3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hJ
  have hpj : pOf decls nq j = decls[nq + j] := getElem!_pos decls (nq + j) (by omega)
  have hkeyj : keyOf (pOf decls nq j) = key := by rw [hpj]; simp [keyOf, hkey3]
  refine step_seq (step_assignI ovD (vv ovP) _ (hD _ (by simp [ovVars])) (by simpa [sev, vv] using gP3)) ?_
  refine step_seq (step_assignI ovDrop (.const 0) 0 (hD _ (by simp [ovVars])) rfl) ?_
  refine step_seq (step_assignI ovK (.const 0) 0 (hD _ (by simp [ovVars])) rfl) ?_
  let Γ4 : Env := (ovK, 0) :: (ovDrop, 0) :: (ovD, cellA C op) :: Γ3
  have g4 : ∀ y, y ≠ ovK → y ≠ ovDrop → y ≠ ovD → Γ4.get y = Γ3.get y := by
    intro y h1 h2 h3; simp only [Γ4, T.Env.get_cons, h1, h2, h3, ite_false]
  let m := marksAt (qOf decls) nq (pOf decls nq) j
  have hP0 : PickSt C F nq np r2 decls m key (pOf decls nq j) H' H' Γ4 0 := by
    refine ⟨agree_refl _ _ _, fun k hk => ?_, by simp (config := {decide := true}) [Γ4, T.Env.get_cons, pickR, bw],
      ⟨op, by simp (config := {decide := true}) [Γ4, T.Env.get_cons], by simpa [pickR, hpj] using hrp⟩⟩
    rw [hI.marks k hk]; simp [markO, pickR, m]
  have hfx4 : OvFix C rb nq np r2 Γ4 := ovFix_cons (ovFix_cons (ovFix_cons hfx3 _ (by decide) _) _ (by decide) _) _ (by decide) _
  refine step_cont (pick_step hok hD hdr hsz hcap hrb hF hA Γ4 hP0 hfx4 (by simp (config := {decide := true}) [Γ4, T.Env.get_cons])
    (by rw [g4 _ (by decide) (by decide) (by decide)]; exact gKey)) (fun t ⟨H5, Γ5, hP5, hfx5, hag5, ht5⟩ => step_here ?_ ht5)
  obtain ⟨o, gD5, hro⟩ := hP5.dval
  have gJ5 : Γ5.get ovJ = some (BitVec.ofNat 64 j) := by
    rw [hag5 _ (by decide), g4 _ (by decide) (by decide) (by decide)]; exact gJ3
  have hA5 : Agree r2 (r2 + 1 + capD) C.H H5 := agree_trans hA (agree_mono hP5.agree (by omega) (by omega))
  have hj2 : r2 + 1 + j < (ctxH C H5).H.length := by show _ < H5.length; rw [hA5.1]; omega
  have hfx5' := ovFix_ctxH hfx5 H5
  refine step_seq (T.step_heapStoreI (ctxOK_ctxH hok) (slotE ovR2 ovJ 1) (vv ovD) (r2 + 1 + j) hj2 (cellA C o)
    (by rw [sev_slot _ _ ovR2 ovJ r2 j 1 hfx5'.r2 gJ5 (by omega)]) (by simpa [sev, vv] using gD5)) ?_
  have hfr : frontAt (qOf decls) nq (pOf decls nq) j = ((pickR decls m key nq).map (qOf decls)).getD (pOf decls nq j) := by
    simp only [frontAt, pickR_nq, hkeyj, m]
  refine fun t ht => (step_assignI ovJ (.op .add [vv ovJ, .const 1]) _ (hD _ (by simp [ovVars]))
    (sev_succV _ ovJ j gJ5) t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H5.set (r2 + 1 + j) (cellA C o), _,
      ⟨agree_set hA5 _ (by omega) (by omega) _, fun j' hj' => ?_, fun k hk => ?_, fun j' hj'' hj' => ?_⟩,
      ovFix_cons hfx5 _ (by decide) _, (by simp (config := {decide := true}) [T.Env.get_cons]), fun y hy => ?_, hq⟩)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
    · obtain ⟨o', ho', hro'⟩ := hI.front j' h
      refine ⟨o', ?_, hro'⟩
      rw [List.getElem?_set, ite_eq_right (by omega), hP5.agree.2 _ (Or.inl (by omega))]; exact ho'
    · subst h
      exact ⟨o, List.getElem?_set_self (by rw [hA5.1]; omega), by rw [hfr]; exact hro⟩
  · rw [List.getElem?_set, ite_eq_right (by omega), hP5.marks k hk]
    simp only [marksAt, pickR_nq, hkeyj, m]
    rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
    · exact hI.key j' hj'' h
    · subst h; simp [keyOf, hkey3]
  · have h0 : y ≠ ovJ := fun e => hy (by simp [e])
    rw [get_cons_ne _ _ _ _ h0]
    have hy' : y ∉ ovK :: pickMods := fun h => hy (by simp only [frontMods, List.mem_cons, List.mem_append] at h ⊢; tauto)
    rw [hag5 y hy', g4 y (fun e => hy (by simp [e, frontMods])) (fun e => hy (by simp [e, frontMods, pickMods]))
      (fun e => hy (by simp [e, frontMods, pickMods]))]
    exact g3 y (fun e => hy (by simp [e, frontMods])) (fun e => hy (by simp [e, frontMods]))
      (fun e => hy (by simp [e, frontMods])) (fun e => hy (by simp [e, frontMods])) (fun e => hy (by simp [e, frontMods]))

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The front loop: every prelude slot filled. -/
theorem front_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hrb : rb + 1 + capD ≤ r2)
    (hF : r2 + 1 + capD ≤ F) (H0 : List (BitVec 64)) (hI0 : FrontInv C F rb capD nq np r2 decls H0 0)
    (Γ0 Γ : Env) (hfix : OvFix C rb nq np r2 Γ) (hJ : Γ.get ovJ = some 0)
    (hag : ∀ y, y ∉ ovVars → Γ.get y = Γ0.get y) :
    Step (Inv (σ := σ) (ctxH C H0) s Γ [] D) (.while (.cmp .lower (vv ovJ) (vv ovNP)) frontBody)
      (fun t => ∃ H' Γ', FrontInv C F rb capD nq np r2 decls H' np ∧ OvFix C rb nq np r2 Γ' ∧
        (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  let I : Ctx → Env → Prop := fun C' Γ' => ∃ H' j, C' = ctxH C H' ∧ j ≤ np ∧
    FrontInv C F rb capD nq np r2 decls H' j ∧ OvFix C rb nq np r2 Γ' ∧ Γ'.get ovJ = some (BitVec.ofNat 64 j) ∧
    (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y)
  have := step_whileCE (σ := σ) (s := s) (D := D) (.cmp .lower (vv ovJ) (vv ovNP)) frontBody I
    (fun C' Γ' => ∃ H', C' = ctxH C H' ∧ FrontInv C F rb capD nq np r2 decls H' np ∧ OvFix C rb nq np r2 Γ' ∧
      (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y))
    (ctxH C H0) Γ ⟨H0, 0, rfl, Nat.zero_le _, hI0, hfix, hJ, hag⟩ ?_
  · intro t ht
    rcases this t ht with hs | ⟨hn, C', Γ', ⟨H', rfl, a, b, c⟩, hq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hn, H', Γ', a, b, c, hq⟩
  intro C' Γ' ⟨H', j, hC, hj, hI, hfx, gJ, hag'⟩
  subst C'
  have hle : decls.size ≤ capD := hdr.2.1
  refine ⟨bw (j < np), sev_lowerV _ _ _ _ _ gJ hfx.np (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : j = np := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', rfl, hI, hfx, hag'⟩
  · have hlt := bw_ne0' h1
    exact fun t ht => (frontBody_step hok hD hdr hsz hcap hrb hF j hlt H' hI Γ' hfx gJ t ht).imp id
      (fun ⟨hn, H'', Γ'', a, b, c, d, hq⟩ => ⟨hn, _, Γ'', ⟨H'', j + 1, rfl, by omega, a, b, c, fun y hy => by
        rw [d y (fun h => hy (by
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · simp [ovVars]
          · exact fm_ov _ h))]; exact hag' y hy⟩, hq⟩)

/-- The stream indices left unmarked, below `k`. -/
def keptI (m : Nat → Bool) (k : Nat) : List Nat := (List.range k).filter (fun k' => !m k')

theorem keptI_succ (m : Nat → Bool) (k : Nat) :
    keptI m (k + 1) = keptI m k ++ (if m k then [] else [k]) := by
  simp only [keptI, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  cases m k <;> simp

theorem keptI_lt (m : Nat → Bool) (k : Nat) : ∀ x ∈ keptI m k, x < k := by
  intro x hx; simp only [keptI, List.mem_filter, List.mem_range] at hx; exact hx.1

theorem keptI_len (m : Nat → Bool) (k : Nat) : (keptI m k).length ≤ k := by
  have := List.Sublist.length_le (List.filter_sublist (p := fun k' => !m k') (l := List.range k))
  simpa [keptI] using this

/-- The rest loop's invariant at stream record `k`. -/
structure RestInv (C : Ctx) (F rb capD nq np r2 : Nat) (decls : Array IDeclaration) (H' : List (BitVec 64))
    (k : Nat) : Prop where
  agree : Agree r2 (r2 + 1 + capD) C.H H'
  front : ∀ j', j' < np → ∃ o, H'[r2 + 1 + j']? = some (cellA C o) ∧
    RecEnc C F C.H o (frontAt (qOf decls) nq (pOf decls nq) j')
  marks : ∀ k', k ≤ k' → k' < nq →
    H'[r2 + 1 + np + k']? = some (bw (marksAt (qOf decls) nq (pOf decls nq) np k' = true))
  kept : ∀ i, i < (keptI (marksAt (qOf decls) nq (pOf decls nq) np) k).length →
    ∃ x, (keptI (marksAt (qOf decls) nq (pOf decls nq) np) k)[i]? = some x ∧ H'[r2 + 1 + np + i]? = C.H[rb + 1 + x]?

/-- One step of the rest loop. -/
theorem restBody_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hrb : rb + 1 + capD ≤ r2)
    (hF : r2 + 1 + capD ≤ F) (k : Nat) (hk : k < nq) (H' : List (BitVec 64)) (hI : RestInv C F rb capD nq np r2 decls H' k)
    (Γ0 Γ : Env) (hfix : OvFix C rb nq np r2 Γ) (hK : Γ.get ovK = some (BitVec.ofNat 64 k))
    (hW : Γ.get ovW = some (BitVec.ofNat 64 (keptI (marksAt (qOf decls) nq (pOf decls nq) np) k).length))
    (hag : ∀ y, y ∉ ovVars → Γ.get y = Γ0.get y) :
    Step (Inv (σ := σ) (ctxH C H') s Γ [] D) restBody (fun t => ∃ H'' Γ', RestInv C F rb capD nq np r2 decls H'' (k + 1) ∧
      OvFix C rb nq np r2 Γ' ∧ Γ'.get ovK = some (BitVec.ofNat 64 (k + 1)) ∧
      Γ'.get ovW = some (BitVec.ofNat 64 (keptI (marksAt (qOf decls) nq (pOf decls nq) np) (k + 1)).length) ∧
      (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y) ∧ Inv (ctxH C H'') s Γ' [] D t) := by
  have hle : decls.size ≤ capD := hdr.2.1
  have hHF : F ≤ C.H.length := hdr.2.2.2.1
  have hA := hI.agree
  have hfx' := ovFix_ctxH hfix H'
  let mF := marksAt (qOf decls) nq (pOf decls nq) np
  let w := (keptI mF k).length
  have hwk : w ≤ k := keptI_len mF k
  have hwk' : (keptI mF k).length ≤ k := keptI_len mF k
  refine step_seq (step_assignI ovT (.op .add [vv ovNP, vv ovK]) _ (hD _ (by simp [ovVars]))
    (sev_addV _ _ _ np k hfx'.np hK)) ?_
  have hfx1 := ovFix_cons hfx' ovT (by decide) (BitVec.ofNat 64 (np + k))
  have hmk : (ctxH C H').H[r2 + 1 + (np + k)]? = some (bw (mF k = true)) := by
    show H'[_]? = _; rw [show r2 + 1 + (np + k) = r2 + 1 + np + k by omega]; exact hI.marks k (Nat.le_refl _) hk
  refine step_seq (step_loadW ovA (slotE ovR2 ovT 1) _ _ hmk (hD _ (by simp [ovVars]))
    (by rw [sev_slot _ _ ovR2 ovT r2 (np + k) 1 hfx1.r2 (by simp (config := {decide := true}) [T.Env.get_cons]) (by omega)])) ?_
  let Γ2 : Env := (ovA, bw (mF k = true)) :: (ovT, BitVec.ofNat 64 (np + k)) :: Γ
  have g2 : ∀ y, y ≠ ovA → y ≠ ovT → Γ2.get y = Γ.get y := by
    intro y h1 h2; simp only [Γ2, T.Env.get_cons, h1, h2, ite_false]
  have hfx2 : OvFix (ctxH C H') rb nq np r2 Γ2 := ovFix_cons hfx1 _ (by decide) _
  have gA2 : Γ2.get ovA = some (bw (mF k = true)) := by simp (config := {decide := true}) [Γ2, T.Env.get_cons]
  have gK2 : Γ2.get ovK = some (BitVec.ofNat 64 k) := by rw [g2 _ (by decide) (by decide)]; exact hK
  have gW2 : Γ2.get ovW = some (BitVec.ofNat 64 w) := by rw [g2 _ (by decide) (by decide)]; exact hW
  have f2 : ∀ y, y ∉ ovVars → Γ2.get y = Γ0.get y := fun y hy =>
    (g2 y (fun e => hy (by simp [e, ovVars])) (fun e => hy (by simp [e, ovVars]))).trans (hag y hy)
  refine step_seq (Q := fun t => ∃ H'' Γ3, RestInv C F rb capD nq np r2 decls H'' (k + 1) ∧
      OvFix C rb nq np r2 Γ3 ∧ Γ3.get ovK = some (BitVec.ofNat 64 k) ∧
      Γ3.get ovW = some (BitVec.ofNat 64 (keptI mF (k + 1)).length) ∧
      (∀ y, y ∉ ovVars → Γ3.get y = Γ0.get y) ∧ Inv (ctxH C H'') s Γ3 [] D t)
    (step_ifI _ _ (sev_eqC _ ovA 0 _ gA2) (fun h0 => ?_) (fun h0 => ?_)) ?_
  · -- unmarked: appended
    have hm : mF k = false := ite10_bw h0
    have hkk : keptI mF (k + 1) = keptI mF k ++ [k] := by rw [keptI_succ, hm]; rfl
    obtain ⟨o, ho, hro⟩ := regAt hdr k (by omega)
    have ho' : (ctxH C H').H[rb + 1 + k]? = some (cellA C o) := by
      show H'[_]? = _; rw [hA.2 _ (Or.inl (by omega))]; exact ho
    refine step_seq (step_loadW ovX (slotE kRB ovK 1) _ _ ho' (hD _ (by simp [ovVars]))
      (by rw [sev_slot _ _ kRB ovK rb k 1 hfx2.rb gK2 (by omega)])) ?_
    refine step_seq (step_assignI ovT (.op .add [vv ovNP, vv ovW]) _ (hD _ (by simp [ovVars]))
      (sev_addV _ _ _ np w (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hfx2.np)
        (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gW2))) ?_
    have hj : r2 + 1 + (np + w) < (ctxH C H').H.length := by
      show _ < H'.length; rw [hA.1]; omega
    refine step_seq (T.step_heapStoreI (ctxOK_ctxH hok) (slotE ovR2 ovT 1) (vv ovX) (r2 + 1 + (np + w)) hj (cellA C o)
      (by rw [sev_slot _ _ ovR2 ovT r2 (np + w) 1 (by
            rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hfx2.r2)
          (by simp (config := {decide := true}) [T.Env.get_cons]) (by omega)])
      (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
    refine fun t ht => (step_assignI ovW (.op .add [vv ovW, .const 1]) _ (hD _ (by simp [ovVars]))
      (sev_succV _ ovW w (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gW2)) t ht).imp id
      (fun ⟨hn, hq⟩ => ⟨hn, H'.set (r2 + 1 + (np + w)) (cellA C o), _,
        ⟨agree_set hA _ (by omega) (by omega) _, fun j' hj' => ?_, fun k' hk1 hk2 => ?_, fun i hi => ?_⟩,
        ovFix_cons (ovFix_cons (ovFix_cons (ovFix_of_ctxH hfx2) _ (by decide) _) _ (by decide) _) _ (by decide) _,
        (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gK2),
        (by simp (config := {decide := true}) [T.Env.get_cons, hkk, w]), fun y hy => ?_, hq⟩)
    · obtain ⟨o', ho1, hro'⟩ := hI.front j' hj'
      exact ⟨o', by rw [List.getElem?_set, ite_eq_right (by omega)]; exact ho1, hro'⟩
    · rw [List.getElem?_set, ite_eq_right (by omega)]; exact hI.marks k' (by omega) hk2
    · rw [hkk, List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · obtain ⟨x, hx, he⟩ := hI.kept i h
        exact ⟨x, by rw [hkk, List.getElem?_append_left h]; exact hx,
          by rw [List.getElem?_set, ite_eq_right (by omega)]; exact he⟩
      · subst h
        refine ⟨k, by rw [hkk, List.getElem?_concat_length], ?_⟩
        rw [show r2 + 1 + np + (keptI mF k).length = r2 + 1 + (np + w) by simp [w]; omega,
          List.getElem?_set_self (by rw [hA.1]; omega), ho]
    · have h1 : y ≠ ovW := fun e => hy (by simp [e, ovVars])
      have h2 : y ≠ ovT := fun e => hy (by simp [e, ovVars])
      have h3 : y ≠ ovX := fun e => hy (by simp [e, ovVars])
      simp only [T.Env.get_cons, h1, h2, h3, ite_false]; exact f2 y hy
  · -- marked: moved into a prelude slot
    have hm : mF k = true := ite10_bw' h0
    have hkk : keptI mF (k + 1) = keptI mF k := by rw [keptI_succ, hm]; simp
    refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H', Γ2,
      ⟨hA, hI.front, fun k' hk1 hk2 => hI.marks k' (by omega) hk2, fun i hi => ?_⟩,
      ovFix_of_ctxH hfx2, gK2, by rw [hkk]; exact gW2, f2, hq⟩)
    rw [hkk] at hi ⊢; exact hI.kept i hi
  · intro t ⟨H'', Γ3, hI3, hfix3, gK3, gW3, hag3, ht3⟩
    refine (step_assignI ovK (.op .add [vv ovK, .const 1]) _ (hD _ (by simp [ovVars])) (sev_succV _ ovK k gK3)
      t ht3).imp id (fun ⟨hn, hq⟩ => ⟨hn, H'', _, hI3, ovFix_cons hfix3 _ (by decide) _,
        by simp (config := {decide := true}) [T.Env.get_cons],
        by rw [get_cons_ne _ _ _ _ (by decide)]; exact gW3, fun y hy => ?_, hq⟩)
    have : y ≠ ovK := fun e => hy (by simp [e, ovVars])
    simp only [T.Env.get_cons, this, ite_false]; exact hag3 y hy

theorem rest_step {C : Ctx} (hok : CtxOK C) {s : AState} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F rb capD nq np r2 : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (hsz : decls.size = nq + np) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64) (hrb : rb + 1 + capD ≤ r2)
    (hF : r2 + 1 + capD ≤ F) (H0 : List (BitVec 64)) (hI0 : RestInv C F rb capD nq np r2 decls H0 0)
    (Γ0 Γ : Env) (hfix : OvFix C rb nq np r2 Γ) (hK : Γ.get ovK = some 0) (hW : Γ.get ovW = some 0)
    (hag : ∀ y, y ∉ ovVars → Γ.get y = Γ0.get y) :
    Step (Inv (σ := σ) (ctxH C H0) s Γ [] D) (.while (.cmp .lower (vv ovK) (vv kNQ)) restBody)
      (fun t => ∃ H' Γ', RestInv C F rb capD nq np r2 decls H' nq ∧ OvFix C rb nq np r2 Γ' ∧
        Γ'.get ovW = some (BitVec.ofNat 64 (keptI (marksAt (qOf decls) nq (pOf decls nq) np) nq).length) ∧
        (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y) ∧ Inv (ctxH C H') s Γ' [] D t) := by
  let mF := marksAt (qOf decls) nq (pOf decls nq) np
  let I : Ctx → Env → Prop := fun C' Γ' => ∃ H' k, C' = ctxH C H' ∧ k ≤ nq ∧
    RestInv C F rb capD nq np r2 decls H' k ∧ OvFix C rb nq np r2 Γ' ∧ Γ'.get ovK = some (BitVec.ofNat 64 k) ∧
    Γ'.get ovW = some (BitVec.ofNat 64 (keptI mF k).length) ∧ (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y)
  have := step_whileCE (σ := σ) (s := s) (D := D) (.cmp .lower (vv ovK) (vv kNQ)) restBody I
    (fun C' Γ' => ∃ H', C' = ctxH C H' ∧ RestInv C F rb capD nq np r2 decls H' nq ∧ OvFix C rb nq np r2 Γ' ∧
      Γ'.get ovW = some (BitVec.ofNat 64 (keptI mF nq).length) ∧ (∀ y, y ∉ ovVars → Γ'.get y = Γ0.get y))
    (ctxH C H0) Γ ⟨H0, 0, rfl, Nat.zero_le _, hI0, hfix, hK, by simp [keptI]; exact hW, hag⟩ ?_
  · intro t ht
    rcases this t ht with hs | ⟨hn, C', Γ', ⟨H', rfl, a, b, c, d⟩, hq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨hn, H', Γ', a, b, c, d, hq⟩
  intro C' Γ' ⟨H', k, hC, hk, hI, hfx, gK, gW, hag'⟩
  subst C'
  have hle : decls.size ≤ capD := hdr.2.1
  refine ⟨bw (k < nq), sev_lowerV _ _ _ _ _ gK hfx.nq (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : k = nq := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', rfl, hI, hfx, gW, hag'⟩
  · have hlt := bw_ne0' h1
    exact fun t ht => (restBody_step hok hD hdr hsz hcap hrb hF k hlt H' hI Γ0 Γ' hfx gK gW hag' t ht).imp id
      (fun ⟨hn, H'', Γ'', a, b, c, d, e, hq⟩ => ⟨hn, _, Γ'', ⟨H'', k + 1, rfl, by omega, a, b, c, d, e⟩, hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem drop_eq_range (decls : Array IDeclaration) (nq np : Nat) (hsz : decls.size = nq + np) :
    decls.toList.drop nq = (List.range np).map (pOf decls nq) := by
  apply List.ext_getElem
  · simp [hsz]
  · intro i h1 h2
    simp only [List.getElem_drop, Array.getElem_toList, List.getElem_map, List.getElem_range, pOf]
    rw [getElem!_pos decls (nq + i) (by simp [hsz] at h1; omega)]

theorem take_eq_range (decls : Array IDeclaration) (nq : Nat) (hnq : nq ≤ decls.size) :
    decls.toList.take nq = (List.range nq).map (qOf decls) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, Array.getElem_toList, List.getElem_map, List.getElem_range, qOf]
    rw [getElem!_pos decls i (by simp at h1; omega)]

/-- **The override pass**: the continuation runs at the second registry, holding con-leche's front
(each prelude slot the stream's own copy where it has one) then the rest of the stream. -/
theorem overP_spec {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (hD : ∀ x ∈ ovVars, x ∈ D) (hDk : kRB ∈ D)
    {F rb capD j0 nq : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls) (hnq : nq ≤ decls.size)
    (hrb : rb + 1 + capD ≤ j0 + 4096) (hF : j0 + 4096 + 1 + capD ≤ F) (hcap : 8 * (j0 + 4096 + 1 + capD) < 2 ^ 64)
    (hRB : Γ.get kRB = some (cellA C rb)) (hNQ : Γ.get kNQ = some (BitVec.ofNat 64 nq))
    (hRA : Γ.get kRA = some (cellA C j0))
    {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ H' Γ', Agree (j0 + 4096) (j0 + 4096 + 1 + capD) C.H H' →
      (∀ y, y ∉ kRB :: ovVars → Γ'.get y = Γ.get y) → Γ'.get kRB = some (cellA C (j0 + 4096)) →
      KeyW (decls.toList.drop nq) →
      DeclsRel C F (j0 + 4096) capD H' ((frontW (decls.toList.drop nq) (decls.toList.take nq)).1 ++
        (frontW (decls.toList.drop nq) (decls.toList.take nq)).2).toArray →
      SpecR (Inv (ctxH C H') s Γ' [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (overP rest) s m R := by
  suffices hM : SpecR (Inv C s Γ [] D) (overP rest) s m R from
    fun t ht => hM t ⟨ht.sr, ht.env, fun _ _ h => absurd h (by simp), ht.decl⟩
  have hle : decls.size ≤ capD := hdr.2.1
  have hHF : F ≤ C.H.length := hdr.2.2.2.1
  let np := decls.size - nq
  let r2 := j0 + 4096
  have hsz : decls.size = nq + np := by omega
  unfold overP
  refine specR_heapLoadI ovN (vv kRB) rb (lt_of_get hdr.1) (hD _ (by simp [ovVars])) (by simpa [sev, vv] using hRB) ?_
  rw [getElem_of_get hdr.1]
  refine specR_assignI ovNP _ (BitVec.ofNat 64 np) (hD _ (by simp [ovVars])) (by
    simp only [sev, vv, T.Env.get_cons, ite_true, show kNQ ≠ ovN by decide, ite_false, hNQ,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]) ?_
  refine specR_assignI ovR2 (offE kRA 4096) (cellA C r2) (hD _ (by simp [ovVars]))
    (sev_off _ C kRA j0 4096 ((by simp (config := {decide := true}) [T.Env.get_cons, hRA]))) ?_
  refine specR_assignI ovK (.const 0) 0 (hD _ (by simp [ovVars])) rfl ?_
  let Γ1 : Env := (ovK, 0) :: (ovR2, cellA C r2) :: (ovNP, BitVec.ofNat 64 np) ::
    (ovN, BitVec.ofNat 64 decls.size) :: Γ
  have hag1 : ∀ y, y ∉ ovVars → Γ1.get y = Γ.get y := by
    intro y hy
    have h1 : y ≠ ovK := fun e => hy (by simp [e, ovVars])
    have h2 : y ≠ ovR2 := fun e => hy (by simp [e, ovVars])
    have h3 : y ≠ ovNP := fun e => hy (by simp [e, ovVars])
    have h4 : y ≠ ovN := fun e => hy (by simp [e, ovVars])
    simp (config := {decide := true}) [Γ1, T.Env.get_cons, h1, h2, h3, h4]
  have hfix1 : OvFix C rb nq np r2 Γ1 :=
    ⟨by rw [hag1 _ (by decide)]; exact hRB, by rw [hag1 _ (by decide)]; exact hNQ,
      by simp (config := {decide := true}) [Γ1, T.Env.get_cons], by simp (config := {decide := true}) [Γ1, T.Env.get_cons]⟩
  -- the marks cleared
  refine specR_cont (clear_step hok hD hdr hsz (by omega) hF Γ Γ1 hfix1
    (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]) hag1) (fun t ⟨H1, Γ2, hA1, hz1, hfix2, hag2, ht2⟩ => ?_)
  refine specR_here ?_ ht2
  -- the prelude slots
  refine specR_assignI ovJ (.const 0) 0 (hD _ (by simp [ovVars])) rfl ?_
  have hI0 : FrontInv C F rb capD nq np r2 decls H1 0 :=
    ⟨agree_mono hA1 (by omega) (by omega), fun _ h => absurd h (by omega),
      fun k hk => by rw [hz1 k hk]; rfl, fun _ _ h => absurd h (by omega)⟩
  refine specR_cont (front_step hok hD hdr hsz (by omega) (by omega) hF H1 hI0 Γ _
    (ovFix_cons hfix2 _ (by decide) _) (by simp (config := {decide := true}) [T.Env.get_cons])
    (fun y hy => by
      have h1 : y ≠ ovJ := fun e => hy (by simp [e, ovVars])
      rw [get_cons_ne _ _ _ _ h1]; exact hag2 y hy)) (fun t ⟨H2, Γ3, hI2, hfix3, hag3, ht3⟩ => ?_)
  refine specR_here ?_ ht3
  -- the rest of the stream
  refine specR_assignI ovK (.const 0) 0 (hD _ (by simp [ovVars])) rfl ?_
  refine specR_assignI ovW (.const 0) 0 (hD _ (by simp [ovVars])) rfl ?_
  have hR0 : RestInv C F rb capD nq np r2 decls H2 0 :=
    ⟨hI2.agree, hI2.front, fun k' _ hk => hI2.marks k' hk, fun i hi => absurd hi (by simp [keptI])⟩
  refine specR_cont (rest_step hok hD hdr hsz (by omega) (by omega) hF H2 hR0 Γ _
    (ovFix_cons (ovFix_cons hfix3 _ (by decide) _) _ (by decide) _) (by simp (config := {decide := true}) [T.Env.get_cons])
    (by simp (config := {decide := true}) [T.Env.get_cons]) (fun y hy => by
      have h1 : y ≠ ovW := fun e => hy (by simp [e, ovVars])
      have h2 : y ≠ ovK := fun e => hy (by simp [e, ovVars])
      simp (config := {decide := true}) [T.Env.get_cons, h1, h2]; exact hag3 y hy))
    (fun t ⟨H3, Γ4, hI, hfix4, gW4, hag4, ht4⟩ => ?_)
  refine specR_here ?_ ht4
  let mF := marksAt (qOf decls) nq (pOf decls nq) np
  let w := (keptI mF nq).length
  have hwq : w ≤ nq := keptI_len mF nq
  refine specR_assignI ovT (.op .add [vv ovNP, vv ovW]) _ (hD _ (by simp [ovVars]))
    (sev_addV _ _ _ np w (ovFix_ctxH hfix4 H3).np gW4) ?_
  have hr2 : r2 < (ctxH C H3).H.length := by show _ < H3.length; rw [hI.agree.1]; omega
  refine specR_heapStoreI (ctxOK_ctxH hok) (vv ovR2) (vv ovT) r2 hr2 (BitVec.ofNat 64 (np + w))
    (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide)]; exact (ovFix_ctxH hfix4 H3).r2)
    (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons]) ?_
  refine specR_assignI kRB (vv ovR2) (cellA C r2) hDk
    (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide)]; exact hfix4.r2) ?_
  let H4 := H3.set r2 (BitVec.ofNat 64 (np + w))
  have hA4 : Agree r2 (r2 + 1 + capD) C.H H4 := agree_set hI.agree r2 (Nat.le_refl _) (by omega) _
  -- the folded list
  let L := (List.range np).map (frontAt (qOf decls) nq (pOf decls nq)) ++ (keptI mF nq).map (qOf decls)
  have hL : (frontW (decls.toList.drop nq) (decls.toList.take nq)).1 ++
      (frontW (decls.toList.drop nq) (decls.toList.take nq)).2 = L := by
    rw [drop_eq_range decls nq np hsz, take_eq_range decls nq hnq, frontW_idx]; rfl
  have hlenL : L.length = np + w := by simp [L, w]
  refine hk H4 _ hA4 (fun y hy => ?_) (by simp (config := {decide := true}) [T.Env.get_cons, r2]) ?_ ?_
  · simp only [List.mem_cons, not_or] at hy
    have h1 : y ≠ ovT := fun e => hy.2 (by simp [e, ovVars])
    simp only [T.Env.get_cons, hy.1, h1, ite_false]
    exact hag4 y hy.2
  · -- every prelude record has a key
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_drop, Array.getElem_toList]
    exact hI2.key j (by simp at hj; omega) (by simp at hj; omega)
  · -- the second registry
    rw [hL]
    refine ⟨?_, ?_, hF, ?_, fun i hi => ?_⟩
    · simp only [List.size_toArray, hlenL, H4]
      exact List.getElem?_set_self (by rw [hI.agree.1]; omega)
    · simp only [List.size_toArray, hlenL]; omega
    · show F ≤ H4.length; rw [hA4.1]; exact hHF
    · simp only [List.size_toArray, hlenL] at hi
      simp only [List.getElem_toArray]
      by_cases hip : i < np
      · obtain ⟨o, ho, hro⟩ := hI.front i hip
        refine ⟨o, ?_, ?_⟩
        · simp only [H4]; rw [List.getElem?_set, ite_eq_right (by omega)]; exact ho
        · rw [List.getElem_append_left (by simp; exact hip)]
          simp only [List.getElem_map, List.getElem_range]
          exact recEnc_keeps hro (agree_keeps hA4 hF)
      · have hiw : i - np < w := by omega
        obtain ⟨x, hx, hkx⟩ := hI.kept (i - np) hiw
        have hxe : (keptI mF nq)[i - np] = x := by
          rw [List.getElem?_eq_getElem hiw] at hx; exact Option.some.inj hx
        have hxl := keptI_lt mF nq _ (List.getElem_mem hiw)
        rw [hxe] at hxl
        obtain ⟨o, ho, hro⟩ := regAt hdr x (by omega)
        refine ⟨o, ?_, ?_⟩
        · simp only [H4]; rw [List.getElem?_set, ite_eq_right (by omega),
            show r2 + 1 + i = r2 + 1 + np + (i - np) by omega, hkx]; exact ho
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.length_map, List.length_range]
          rw [hxe]; simp only [qOf]; rw [getElem!_pos decls x (by omega)]
          exact recEnc_keeps hro (agree_keeps hA4 hF)

end ConPanqueque.Prelude
