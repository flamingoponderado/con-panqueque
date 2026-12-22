import ConPanqueque.T.Decl.Gen
import ConPanqueque.T.Decl.Lists
import ConPanqueque.T.Big.LitIntern
import ConPanqueque.T.Big.NatBinBase
import ConPanqueque.T.LsInternT
import ConPanqueque.T.LvlMk
import ConPanqueque.T.SubstLsTop
import ConPanqueque.T.EIntern2
import ConPanqueque.T.Core.Unfold
import ConPanqueque.T.CtxTr
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Register programs in Pancake

`opsP` runs a list of `Op`s over a register block in the value heap; `specR_opsI` says that it does what
`runOps` does, whatever the answer the caller computes afterwards.
-/

namespace ConPanqueque.T.Decl.Gen

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big

set_option autoImplicit false

/-! ## Rules for a program ahead of its twin

The program state `s` moves while the twin's answer stays the one it computes from an earlier state. -/

section
variable {σ : Type}

/-- The run a spec is about is one the twin makes. -/
theorem specR_path {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (h : SpecR P c s m R) :
    SpecR P c s m (fun a w s' t => R a w s' t ∧ m s = .ok (a, s')) := by
  intro t ht
  rcases h t ht with hs | ⟨w, hr, a, s', hm, hq⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, hr, a, s', hm, hq, hm⟩

/-- A step that only has to succeed. -/
theorem specR_pathBind {α β : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α} {K : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (h : SpecR P c s (m >>= fun _ _ => K s) R) :
    SpecR P c s K R := by
  intro t ht
  rcases h t ht with hs | ⟨w, hr, a, s', hm, hq⟩
  · exact Or.inl hs
  · obtain ⟨x, s1, _, h2⟩ := bind_ok hm
    exact Or.inr ⟨w, hr, a, s', h2, hq⟩

/-- A call whose answer the twin does not read off (its run is recorded). -/
theorem specR_callPath {α β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (Rf : α → BitVec 64 → AState → PState σ → Prop) (Qx : α → BitVec 64 → AState → List (BitVec 64) → Prop)
    (hRf : ∀ a w s' st, Rf a w s' st → ∃ H', Qx a w s' H' ∧ SR (ctxH C H') s' st)
    (hspec : SpecR (Pre C s (ps.zip vs)) B s m Rf)
    (hk : ∀ a w s' H', Qx a w s' H' → m s = .ok (a, s') →
      SpecR (Inv (ctxH C H') s' ((x, w) :: Γ) [] D) rest s' (fun _ => K s) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s K R :=
  specR_pathBind (specR_callNIA x f ps es B vs hnd hl hx hC hes (fun a w s' t => Rf a w s' t ∧ m s = .ok (a, s'))
    (fun a w s' H' => Qx a w s' H' ∧ m s = .ok (a, s'))
    (fun a w s' st h => let ⟨H', h2, h3⟩ := hRf a w s' st h.1; ⟨H', ⟨h2, h.2⟩, h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps vs hl hlk) (specR_path hspec))
    (fun a w s' H' hq => hk a w s' H' hq.1 hq.2))

/-- What a node interner's call gives its caller: the handle, the heap grown. -/
abbrev QE {k : IdxKind} (C : Ctx) (a : Idx k) (w : BitVec 64) (_ : AState) (H' : List (BitVec 64)) : Prop :=
  C.H <+: H' ∧ w = Enc.idxW a

theorem hRfE (C : Ctx) : ∀ (a : EIdx) w s' (st : PState σ), PostE C a w s' st → ∃ H', QE C a w s' H' ∧ SR (ctxH C H') s' st :=
  fun _ _ _ _ h => ⟨C.H, ⟨List.prefix_refl _, h.1⟩, h.2⟩
theorem hRfK (C : Ctx) : ∀ (a : EIdx) w s' (st : PState σ), PostK C a w s' st → ∃ H', QE C a w s' H' ∧ SR (ctxH C H') s' st :=
  fun _ _ _ _ ⟨H', h1, h2, h3⟩ => ⟨H', ⟨h1, h2⟩, h3⟩
theorem hRfL (C : Ctx) : ∀ (a : LIdx) w s' (st : PState σ), PostL C a w s' st → ∃ H', QE C a w s' H' ∧ SR (ctxH C H') s' st :=
  fun _ _ _ _ h => ⟨C.H, ⟨List.prefix_refl _, h.1⟩, h.2⟩

end

/-! ## The program -/

def gB := ofString "gen_b"
def gX := ofString "gen_x"
def gY := ofString "gen_y"
def gZ := ofString "gen_z"
def gK := ofString "gen_k"

/-- The locals an operation writes. -/
def opL : List MlS := [gX, gY, gZ, gK]

/-- Register `i`'s cell. -/
def rgE (i : Nat) : ExpHOL 64 := .op .add [vv gB, .const (BitVec.ofNat 64 (8 * i))]
def ldP (C : Ctx) (x : MlS) (i : Nat) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + i))))) k
def ldRg (x : MlS) (i : Nat) (k : ProgHOL 64) : ProgHOL 64 := .seq (.assign .local x (.load .one (rgE i))) k
def callP (x f : MlS) (es : List (ExpHOL 64)) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, x), none)) f es) k

/-- The one-level list of the level in `gY`, into `gY`; then the pinned constant at it. -/
def cstLs (C : Ctx) (p : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  alloc1 C gK (vv gY) (callP gY fInternLs [vv gK, .const 1] (ldP C gX p (callP gZ fInternConst [vv gX, vv gY] rest)))

/-- Intern the node into `gZ`. -/
def nodeP (C : Ctx) : Op → ProgHOL 64 → ProgHOL 64
  | .cst p, rest => ldP C gX p (ldP C gY (pinCount + 0) (callP gZ fInternConst [vv gX, vv gY] rest))
  | .cst0 p, rest => ldP C gY (pinCount + 1) (cstLs C p rest)
  | .cst1 p, rest => ldP C gY (pinCount + 1) (callP gY fInternLSucc [vv gY] (cstLs C p rest))
  | .app a b, rest => ldRg gX a (ldRg gY b (callP gZ fInternApp [vv gX, vv gY] rest))
  | .all a b, rest => ldRg gX a (ldRg gY b (callP gZ fInternForallE [vv gX, vv gY] rest))
  | .lit k, rest => alloc2 C gK (.const 1) (.const (BitVec.ofNat 64 k)) (callP gZ fLitB [vv gK] rest)
  | .fv i a, rest => ldRg gX a (callP gZ fInternFVar [vv gX, .const (BitVec.ofNat 64 i)] rest)
  | .proj p a, rest => ldP C gX p (ldRg gY a (callP gZ fInternProj [vv gX, vv gY, .const 0] rest))
  | .prop, rest => ldP C gX (pinCount + 1) (callP gZ fInternSort [vv gX] rest)

/-- Run the operations, the next register being `k`. -/
def opsP (C : Ctx) : Nat → List Op → ProgHOL 64 → ProgHOL 64
  | _, [], rest => rest
  | k, o :: r, rest => nodeP C o (.seq (.store (rgE k) (vv gZ)) (opsP C (k + 1) r rest))

/-- The interners' code. -/
structure GenCodes (C : Ctx) : Prop where
  cst : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  srt : C.code.lookup fInternSort = some ([(lEu, .one)], sortBody, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  all : C.code.lookup fInternForallE = some ([(lEf, .one), (lEa, .one)], bin2Body forDataE 15, .one)
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  proj : C.code.lookup fInternProj = some ([(lEp, .one), (lEe, .one), (lIw, .one)], projBody, .one)
  succ : C.code.lookup fInternLSucc = some ([(lEu, .one)], internLSuccBody, .one)
  ls : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one)
  lit : LitHash.LitBCode C

/-! ## Its refinement -/

/-- The register block at cell `o` (`N` cells) holds `rg`. -/
def RegsAt (H : List (BitVec 64)) (o N : Nat) (rg : List EIdx) : Prop :=
  o + N ≤ H.length ∧ ∀ i e, rg[i]? = some e → H[o + i]? = some (Enc.idxW e)

theorem RegsAt.mono {H H' : List (BitVec 64)} {o N : Nat} {rg : List EIdx} (h : RegsAt H o N rg) (hp : H <+: H') :
    RegsAt H' o N rg := ⟨Nat.le_trans h.1 hp.length_le, fun i e hi => get_prefix (h.2 i e hi) hp⟩

theorem RegsAt.push {H : List (BitVec 64)} {o N : Nat} {rg : List EIdx} (h : RegsAt H o N rg) (hN : rg.length < N)
    (e : EIdx) : RegsAt (H.set (o + rg.length) (Enc.idxW e)) o N (rg ++ [e]) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun i x hi => ?_⟩
  by_cases hl : i < rg.length
  · rw [List.getElem?_append_left hl] at hi
    rw [List.getElem?_set_ne (by omega)]; exact h.2 i x hi
  · have hl2 : i = rg.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
    subst hl2
    simp only [List.getElem?_concat_length, Option.some.injEq] at hi
    subst hi
    exact List.getElem?_set_self (by have := h.1; omega)

/-- The locals outside `opL` are kept. -/
def Fr (Γ' Γ : Env) : Prop := ∀ x, x ∉ opL → Γ'.get x = Γ.get x

theorem Fr.refl (Γ : Env) : Fr Γ Γ := fun _ _ => rfl
theorem Fr.trans {Γ1 Γ2 Γ3 : Env} (h : Fr Γ1 Γ2) (h' : Fr Γ2 Γ3) : Fr Γ1 Γ3 := fun x hx => (h x hx).trans (h' x hx)
theorem Fr.cons {Γ' Γ : Env} {x : MlS} (v : BitVec 64) (hx : x ∈ opL) (h : Fr Γ' Γ) : Fr ((x, v) :: Γ') Γ := by
  intro y hy
  have hne : y ≠ x := fun e => hy (by rw [e]; exact hx)
  rw [Env.get_cons, ite_eq_right hne]; exact h y hy

theorem opL_get {Γ' Γ : Env} (h : Fr Γ' Γ) : Γ'.get gB = Γ.get gB := h gB (by decide)

section
variable {σ : Type}

theorem specR_ldRI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} {o N : Nat} {rg : List EIdx} (hr : RegsAt C.H o N rg)
    (hb : Γ.get gB = some (cellA C o)) (x : MlS) (hx : x ∈ D) (i : Nat) (hi : i < rg.length)
    (h : SpecR (Inv C s ((x, Enc.idxW (rg.getD i default)) :: Γ) M D) rest s K R) :
    SpecR (Inv C s Γ M D) (ldRg x i rest) s K R := by
  have e : rg[i]? = some (rg.getD i default) := by simp [List.getD, hi]
  exact UD.specR_heapLoadI' x _ (o + i) _ (hr.2 i _ e) hx (by
    simp only [rgE, sev, sev_vv, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact congrArg some (cellA_add_ofNat C o i)) h

theorem specR_ldPI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (hx : x ∈ D) (i : Nat) (w : BitVec 64)
    (hw : C.EH[C.PO + i]? = some w)
    (h : SpecR (Inv C s ((x, w) :: Γ) M D) rest s K R) : SpecR (Inv C s Γ M D) (ldP C x i rest) s K R :=
  specR_envLoadI x _ (C.PO + i) w hx rfl hw h

theorem name_cell {C : Ctx} (hok : CtxOK C) (i : Nat) (hi : i < pinCount) :
    C.EH[C.PO + i]? = some (Enc.idxW C.pins.names[i]!) := by
  have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
  rw [hok.pinsRel.2.1 i hi']; simp [hi']

/-- The pinned constant at the one level in `gY`. -/
theorem specR_cstLsI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C)
    (hc : GenCodes C) {D : List MlS} (hD : ∀ x, x ∈ opL → x ∈ D) {H : List (BitVec 64)} {s : AState} {Γ : Env} {rest : ProgHOL 64}
    {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (p : Nat) (hp : p < pinCount) (l : LIdx)
    (hy : Γ.get gY = some (Enc.idxW l))
    (hk : ∀ H' s' Γ' h, H <+: H' → (do let zs ← internLsNode [l]; internE (.const C.pins.names[p]! zs) : AM EIdx) s =
        .ok (h, s') → Fr Γ' Γ → Γ'.get gZ = some (Enc.idxW h) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (fun _ => K s) R) :
    SpecR (Inv (ctxH C H) s Γ [] D) (cstLs C p rest) s K R := by
  unfold cstLs callP
  refine specR_alloc1I (ctxOK_H hok H) gK (vv gY) (Enc.idxW l) (hD _ (by decide))
    (fun v => by simp only [sev_vv, Env.get_cons]; rw [ite_eq_right (by decide)]; exact hy) (fun H2 ws hp2 hws => ?_)
  have g0 := img1_get H2 ws (Enc.idxW l) hws
  have h3 := img1_prefix H2 ws (Enc.idxW l) hws
  have hl3 : ((H2 ++ ws).set H2.length (Enc.idxW l)).length = H2.length + 1 := by simp [hws]
  generalize (H2 ++ ws).set H2.length (Enc.idxW l) = H3 at g0 h3 hl3 ⊢
  refine specR_callPath (C := ctxH C H3) gY fInternLs [pKey, lEc] [vv gK, .const 1] internLsBody
    [cellA C H2.length, 1] (by decide) rfl (hD _ (by decide)) hc.ls
    ⟨by simp [Env.get_cons]; rfl, rfl, trivial⟩ (PostLs (ctxH (ctxH C H3) H2)) (fun a w _ H' => H' = H2 ∧ w = Enc.idxW a)
    (fun a w s' st h => ⟨H2, ⟨rfl, h.1⟩, h.2⟩)
    (internLs_body_spec ra (ctxH C H3) (ctxOK_H hok _) s [l] H2.length H2 h3 (Nat.le_refl _)
      (by show H2.length + 1 ≤ H3.length; omega) (by simp)
      (fun j hj => by
        have : j = 0 := by simpa using hj
        subst this; exact g0)) (fun zs w s1 H4 hw h1 => ?_)
  obtain ⟨rfl, rfl⟩ := hw
  refine specR_ldPI (C := ctxH C H4) gX (hD _ (by decide)) p _ (name_cell (C := ctxH C H4) (ctxOK_H hok _) p hp) ?_
  refine specR_callPath (C := ctxH C H4) gZ fInternConst [lEn, lEus] [vv gX, vv gY] constBody
    [Enc.idxW C.pins.names[p]!, Enc.idxW zs] (by decide) rfl (hD _ (by decide)) hc.cst
    ⟨by simp [Env.get_cons]; rfl, by simp only [sev_vv, Env.get_cons]; rw [ite_eq_right (by decide), ite_eq_left trivial], trivial⟩
    (PostE (ctxH C H4)) (QE (ctxH C H4)) (hRfE _)
    (const_body_spec ra (ctxH C H4) (ctxOK_H hok _) s1 _ _) (fun h w s2 H5 hw h2 => ?_)
  obtain ⟨hp5, rfl⟩ := hw
  exact hk H5 s2 _ h (List.IsPrefix.trans hp2 hp5) (by rw [bind_run h1]; exact h2)
    (Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.refl _)))))
    (by simp [Env.get_cons])

theorem forallE_body_spec' (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (s : AState)
    (f a : EIdx) : SpecR (Pre (σ := σ) C s [(lEf, Enc.idxW f), (lEa, Enc.idxW a)]) (bin2Body forDataE 15) s
      (internForallEE f a) (PostE C) :=
  bin2_body_spec C hok forDataE 15 internForallEE (fun st f a => st.internForallE f a)
    (fun t st f a hR kbd lkb lef lea ldir lfle hw =>
      eInternForallE_spec ra t C.L C.FLn C.FLl C.FLs C.FLe C.KB st f a hR hok.sepFor kbd (kb_ne_kb8 _) hok.b0For
        hok.b1For lkb lef lea ldir lfle hw)
    (fun s f a t hsr => internForallEE_eq s f a (Nat.le_trans (tabAt_size_le hsr.e.p6) (hok.sepFor.cap 0 (by decide)))
      (Nat.le_trans (tabAt_size_le hsr.e.s6) (hok.sepFor.cap 1 (by decide))))
    (fun s f a h s' hw h1 h2 hr => internForallEE_wf hw h1 h2 hr)
    s f a

/-- One node. -/
theorem specR_nodeI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C)
    (hc : GenCodes C) {D : List MlS} (hD : ∀ x, x ∈ opL → x ∈ D) {H : List (BitVec 64)} {s : AState} {Γ : Env}
    {rest : ProgHOL 64} {K : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} {o N : Nat} {rg : List EIdx}
    (hr : RegsAt H o N rg) (hb : Γ.get gB = some (cellA C o)) (op : Op) (ho : op.ok rg.length = true)
    (hk : ∀ H' s' Γ' h, H <+: H' → runOp C.pins rg op s = .ok (h, s') → Fr Γ' Γ →
      Γ'.get gZ = some (Enc.idxW h) → SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (fun _ => K s) R) :
    SpecR (Inv (ctxH C H) s Γ [] D) (nodeP C op rest) s K R := by
  have dX := hD gX (by decide)
  have dY := hD gY (by decide)
  have dZ := hD gZ (by decide)
  have hokH := ctxOK_H hok H
  have hb' : ∀ (x : MlS) (v : BitVec 64), x ∈ opL → Env.get ((x, v) :: Γ) gB = some (cellA C o) := fun x v hx => by
    have hne : gB ≠ x := fun e => absurd (show gB ∈ opL by rw [e]; exact hx) (by decide)
    rw [Env.get_cons, ite_eq_right hne]; exact hb
  have two : ∀ (vx vy : BitVec 64), EvAll (fun e v => sev ((gY, vy) :: (gX, vx) :: Γ) e = some v) [vv gX, vv gY] [vx, vy] :=
    fun vx vy => ⟨by simp only [sev_vv, Env.get_cons]; rw [ite_eq_right (by decide), ite_eq_left trivial],
      by simp only [sev_vv, Env.get_cons]; rw [ite_eq_left trivial], trivial⟩
  have fin : ∀ (Γ' : Env) (v : BitVec 64), Env.get ((gZ, v) :: Γ') gZ = some v := fun Γ' v => by simp [Env.get_cons]
  have f3 : ∀ (a b c : BitVec 64), Fr ((gZ, a) :: (gY, b) :: (gX, c) :: Γ) Γ := fun a b c =>
    Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.refl _)))
  have f2 : ∀ (a c : BitVec 64), Fr ((gZ, a) :: (gX, c) :: Γ) Γ := fun a c =>
    Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.refl _))
  cases op with
  | cst p =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    refine specR_ldPI (C := ctxH C H) gX dX p _ (name_cell hokH p ho) ?_
    refine specR_ldPI (C := ctxH C H) gY dY _ _ (pin_emptyLevels_cell hokH) ?_
    refine specR_callPath (C := ctxH C H) gZ fInternConst [lEn, lEus] [vv gX, vv gY] constBody _ (by decide) rfl dZ hc.cst
      (two _ _) (PostE (ctxH C H)) (QE (ctxH C H)) (hRfE _) (const_body_spec ra (ctxH C H) hokH s _ _)
      (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h hp5 h2 (f3 _ _ _) (fin _ _)
  | cst0 p =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    refine specR_ldPI (C := ctxH C H) gY dY _ _ (pin_zeroLevel_cell hokH) ?_
    exact specR_cstLsI ra hok hc hD p ho C.pins.zeroLevel (by simp [Env.get_cons]; rfl)
      (fun H' s' Γ' h h1 h2 h3 h4 => hk H' s' Γ' h h1 h2 (h3.trans (Fr.cons _ (by decide) (Fr.refl _))) h4)
  | cst1 p =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    refine specR_ldPI (C := ctxH C H) gY dY _ _ (pin_zeroLevel_cell hokH) ?_
    refine specR_callPath (C := ctxH C H) gY fInternLSucc [lEu] [vv gY] internLSuccBody [Enc.idxW C.pins.zeroLevel]
      (by decide) rfl dY hc.succ ⟨by simp [Env.get_cons]; rfl, trivial⟩ (PostL (ctxH C H)) (QE (ctxH C H)) (hRfL _)
      (internLSucc_body_spec ra (ctxH C H) hokH s _) (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact specR_cstLsI ra hok hc hD p ho h (by simp [Env.get_cons])
      (fun H' s' Γ' h' h1' h2' h3 h4 => hk H' s' Γ' h' (List.IsPrefix.trans hp5 h1') (by
        show (internLNode (.succ C.pins.zeroLevel) >>= fun one => _) s = _
        rw [bind_run h2]; exact h2') (h3.trans (Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.refl _)))) h4)
  | app a b =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine specR_ldRI (C := ctxH C H) hr hb gX dX a ho.1 ?_
    refine specR_ldRI (C := ctxH C H) hr (hb' _ _ (by decide)) gY dY b ho.2 ?_
    refine specR_callPath (C := ctxH C H) gZ fInternApp [lEf, lEa] [vv gX, vv gY] internAppBody _ (by decide) rfl dZ hc.app
      (two _ _) (PostE (ctxH C H)) (QE (ctxH C H)) (hRfE _) (internApp_body_spec ra (ctxH C H) hokH s _ _)
      (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h hp5 h2 (f3 _ _ _) (fin _ _)
  | all a b =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine specR_ldRI (C := ctxH C H) hr hb gX dX a ho.1 ?_
    refine specR_ldRI (C := ctxH C H) hr (hb' _ _ (by decide)) gY dY b ho.2 ?_
    refine specR_callPath (C := ctxH C H) gZ fInternForallE [lEf, lEa] [vv gX, vv gY] (bin2Body forDataE 15) _
      (by decide) rfl dZ hc.all (two _ _) (PostE (ctxH C H)) (QE (ctxH C H)) (hRfE _)
      (forallE_body_spec' ra (ctxH C H) hokH s _ _) (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h hp5 h2 (f3 _ _ _) (fin _ _)
  | lit k =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine specR_alloc2I hokH gK (.const 1) (.const (BitVec.ofNat 64 k)) 1 (BitVec.ofNat 64 k) (hD _ (by decide))
      (fun _ => rfl) (fun _ => rfl) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws 1 (BitVec.ofNat 64 k) hws
    have h3 := img2_prefix H2 ws 1 (BitVec.ofNat 64 k) hws
    generalize ((H2 ++ ws).set H2.length 1).set (H2.length + 1) (BitVec.ofNat 64 k) = H3 at g0 g1 h3 ⊢
    have hlim : Enc.limbs k = [BitVec.ofNat 64 k] := by rw [limbs_small k ho.2, ite_eq_right (by omega)]
    have hblk : BlkAt H3 H2.length (Enc.limbs k) := by
      rw [hlim]
      refine ⟨g0, fun i hi => ?_⟩
      have : i = 0 := by simpa using hi
      subst this; simpa using g1
    refine specR_callPath (C := ctxH C H3) gZ fLitB [iLx] [vv gK] (litBlkBody (ctxH C H3)) [cellA C H2.length] (by decide) rfl dZ hc.lit.1
      ⟨by simp [Env.get_cons]; rfl, trivial⟩ (PostK (ctxH C H3)) (QE (ctxH C H3)) (hRfK _)
      (litBlk_spec ra (ctxH C H3) (ctxOK_H hok _) hc.lit.2 s k H2.length hblk) (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h ((List.IsPrefix.trans hp2 h3).trans hp5) h2
      (Fr.cons _ (by decide) (Fr.cons _ (by decide) (Fr.refl _))) (fin _ _)
  | fv i a =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine specR_ldRI (C := ctxH C H) hr hb gX dX a ho.2 ?_
    refine specR_callPath (C := ctxH C H) gZ fInternFVar [lEty, lIw] [vv gX, .const (BitVec.ofNat 64 i)] fvarBody
      [_, (UInt64.ofNat i).toBitVec] (by decide) rfl dZ hc.fv
      ⟨by simp only [sev_vv, Env.get_cons]; rw [ite_eq_left trivial], rfl, trivial⟩ (PostE (ctxH C H)) (QE (ctxH C H)) (hRfE _)
      (fvar_body_spec ra (ctxH C H) hokH s i _ ho.1) (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h hp5 h2 (f2 _ _) (fin _ _)
  | proj p a =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine specR_ldPI (C := ctxH C H) gX dX p _ (name_cell hokH p ho.1) ?_
    refine specR_ldRI (C := ctxH C H) hr (hb' _ _ (by decide)) gY dY a ho.2 ?_
    refine specR_callPath (C := ctxH C H) gZ fInternProj [lEp, lEe, lIw] [vv gX, vv gY, .const 0] projBody
      [_, _, BitVec.ofNat 64 0] (by decide) rfl dZ hc.proj
      ⟨(two _ _).1, (two _ _).2.1, rfl, trivial⟩ (PostE (ctxH C H)) (QE (ctxH C H)) (hRfE _)
      (proj_body_spec ra (ctxH C H) hokH s _ 0 _ (by decide)) (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h hp5 h2 (f3 _ _ _) (fin _ _)
  | prop =>
    refine specR_ldPI (C := ctxH C H) gX dX _ _ (pin_zeroLevel_cell hokH) ?_
    refine specR_callPath (C := ctxH C H) gZ fInternSort [lEu] [vv gX] sortBody [_] (by decide) rfl dZ hc.srt
      ⟨by simp only [sev_vv, Env.get_cons]; rw [ite_eq_left trivial], trivial⟩ (PostE (ctxH C H)) (QE (ctxH C H)) (hRfE _)
      (sort_body_spec ra (ctxH C H) hokH s _) (fun h w s2 H5 hw h2 => ?_)
    obtain ⟨hp5, rfl⟩ := hw
    exact hk H5 s2 _ h hp5 h2 (f2 _ _) (fin _ _)

/-- **A register program does what `runOps` does.** -/
theorem specR_opsI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C)
    (hc : GenCodes C) {D : List MlS} (hD : ∀ x, x ∈ opL → x ∈ D) {H0 : List (BitVec 64)} {rest : ProgHOL 64} {o N : Nat}
    (ho0 : H0.length ≤ o) {R : β → BitVec 64 → AState → PState σ → Prop} :
    ∀ (ops : List Op) (rg : List EIdx) (H : List (BitVec 64)) (s : AState) (Γ : Env) (K : AM β), H0 <+: H →
      RegsAt H o N rg → Γ.get gB = some (cellA C o) → rg.length + ops.length ≤ N → opsOK rg.length ops = true →
      (∀ H' rg' s' Γ', H0 <+: H' → RegsAt H' o N rg' → runOps C.pins ops rg s = .ok (rg', s') → Fr Γ' Γ →
        SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (fun _ => K s) R) →
      SpecR (Inv (ctxH C H) s Γ [] D) (opsP C rg.length ops rest) s K R
  | [], rg, H, s, Γ, K, h0, hr, _, _, _, hk => hk H rg s Γ h0 hr rfl (Fr.refl _)
  | op :: ops, rg, H, s, Γ, K, h0, hr, hb, hN, ho, hk => by
    simp only [opsOK, Bool.and_eq_true] at ho
    simp only [List.length_cons] at hN
    unfold opsP
    refine specR_nodeI ra hok hc hD hr hb op ho.1 (fun H1 s1 Γ1 h hp1 h1 hf hz => ?_)
    have hr1 := hr.mono hp1
    refine specR_heapStoreI (C := ctxH C H1) (ctxOK_H hok _) (rgE rg.length) (vv gZ) (o + rg.length)
      (by show o + rg.length < H1.length; have := hr1.1; omega) (Enc.idxW h) (by
        simp only [rgE, sev, sev_vv, opL_get hf, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        exact congrArg some (cellA_add_ofNat C o rg.length)) (by simp only [sev_vv, hz]) ?_
    have e : rg.length + 1 = (rg ++ [h]).length := by simp
    rw [e]
    refine specR_opsI ra hok hc hD ho0 ops (rg ++ [h]) _ s1 Γ1 (fun _ => K s) ?_ (hr1.push (by omega) h)
      (by rw [opL_get hf]; exact hb) (by simp; omega) (by rw [← e]; exact ho.2)
      (fun H' rg' s' Γ' h0' hr' hrun hf' => hk H' rg' s' Γ' h0' hr' (by
        show (runOp C.pins rg op >>= fun x => _) s = _; rw [bind_run h1]; exact hrun) (hf'.trans hf))
    exact prefix_set_ge (h0.trans hp1) _ (by omega) _

end

end ConPanqueque.T.Decl.Gen
