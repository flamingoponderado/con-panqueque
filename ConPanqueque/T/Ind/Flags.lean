import ConPanqueque.T.Ind.Shape
import ConPanqueque.T.Core.NzWalk

/-!
# A member's feature flags (`BlockShape.flagsAt`)

`fgaBody(sh, i)`: member `i`'s flags as one word (`flagW`): the declared ones, read from its type record's flags
cell, or at a block without declared flags the derived ones (`derivedFlags`), computed from the shape.
`bdpBody(sh)`: `boundedProp`; `nrlE`: `noRules` as a test on two of the shape's cells.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## The flags' bits -/

theorem flagW_imp (f : ConLeche.IndFlags) : flagW f &&& 2 = 2 * boolW f.isImpredicative := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem flagW_isK (f : ConLeche.IndFlags) : flagW f &&& 4 = 4 * boolW f.isK := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem flagW_proj (f : ConLeche.IndFlags) : flagW f &&& 8 = 8 * boolW f.hasProjections := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem flagW_eta (f : ConLeche.IndFlags) : flagW f &&& 16 = 16 * boolW f.hasEta := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem flagW_large (f : ConLeche.IndFlags) : flagW f &&& 32 = 32 * boolW f.hasLargeElim := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- A flags word's bit `k` as a test. -/
def flagT (w : ExpHOL 64) (k : BitVec 64) : ExpHOL 64 := .cmp .notEqual (.op .and [w, .const k]) (.const 0)

theorem sev_flagT {Γ : Env} {e : ExpHOL 64} {w k : BitVec 64} {b : Bool} (h : sev Γ e = some w) (hk : k ≠ 0)
    (hb : w &&& k = k * boolW b) : sev Γ (flagT e k) = some (boolW b) := by
  simp only [flagT, sev, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hb]
  cases b
  · simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have h1 : k * boolW true = k := by simp [boolW]
    rw [h1]; simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hk

theorem sev_addE {Γ : Env} {a b : ExpHOL 64} {x y : BitVec 64} (ha : sev Γ a = some x) (hb : sev Γ b = some y) :
    sev Γ (.op .add [a, b]) = some (x + y) := by simp [sev, ha, hb]

theorem sev_mulE {Γ : Env} {a b : ExpHOL 64} {x y : BitVec 64} (ha : sev Γ a = some x) (hb : sev Γ b = some y) :
    sev Γ (.panop .mul [a, b]) = some (x * y) := by simp [sev, ha, hb]

theorem sev_andE {Γ : Env} {a b : ExpHOL 64} {x y : BitVec 64} (ha : sev Γ a = some x) (hb : sev Γ b = some y) :
    sev Γ (.op .and [a, b]) = some (x &&& y) := by simp [sev, ha, hb]

theorem sev_flagF {Γ : Env} {e : ExpHOL 64} {w k : BitVec 64} {b : Bool} (h : sev Γ e = some w) (hk : k ≠ 0)
    (hb : w &&& k = k * boolW b) : sev Γ (.cmp .equal (.op .and [e, .const k]) (.const 0)) = some (boolW (!b)) := by
  simp only [sev, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hb]
  cases b
  · simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have h1 : k * boolW true = k := by simp [boolW]
    rw [h1]; simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hk

/-! ## Truth values as words -/

theorem sev_andB {Γ : Env} {a b : ExpHOL 64} {x y : Bool} (ha : sev Γ a = some (boolW x)) (hb : sev Γ b = some (boolW y)) :
    sev Γ (.op .and [a, b]) = some (boolW (x && y)) := by
  rw [sev_andE ha hb]; cases x <;> cases y <;> rfl

theorem sev_notB {Γ : Env} {a : ExpHOL 64} {x : Bool} (ha : sev Γ a = some (boolW x)) :
    sev Γ (.cmp .equal a (.const 0)) = some (boolW (!x)) := by
  simp only [sev, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; cases x <;> rfl

theorem sev_neB {Γ : Env} {a b : ExpHOL 64} {x y : Bool} (ha : sev Γ a = some (boolW x)) (hb : sev Γ b = some (boolW y)) :
    sev Γ (.cmp .notEqual a b) = some (boolW (x != y)) := by
  simp only [sev, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; cases x <;> cases y <;> rfl

theorem specR_ifB {α : Type} {σ : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {e : ExpHOL 64} {b : Bool} (he : sev Γ e = some (boolW b))
    (h1 : b = true → SpecR (Inv C s Γ M D) c1 s m R) (h2 : b = false → SpecR (Inv C s Γ M D) c2 s m R) :
    SpecR (Inv C s Γ M D) (.ite e c1 c2) s m R := by
  cases b
  · exact specR_ifI _ _ he (fun h => absurd rfl h) (fun _ => h2 rfl)
  · exact specR_ifI _ _ he (fun _ => h1 rfl) (fun h => absurd h (by decide))

/-! ## One member's flags -/

def fgaS := ofString "fga_s"
def fgaI := ofString "fga_i"
def fgaF := ofString "fga_f"
def fgaB := ofString "fga_b"
def fgaQ := ofString "fga_q"
def fgaW := ofString "fga_w"
def fgaP := ofString "fga_p"
def fgaL := ofString "fga_l"
def fgaM := ofString "fga_m"
def fgaK := ofString "fga_k"
def fgaNi := ofString "fga_ni"
def fgaC := ofString "fga_c"
def fgaN := ofString "fga_n"
def fgaNf := ofString "fga_nf"
def fFga := ofString "flagsAt"

def fgaParams : List MlS := [fgaS, fgaI]
def fgaLocals : List MlS := [fgaF, fgaB, fgaQ, fgaW, fgaP, fgaL, fgaM, fgaK, fgaNi, fgaC, fgaN, fgaNf]

def fgaBase : ExpHOL 64 :=
  .op .add [.op .add [.const 1, .panop .mul [vv fgaP, .const 2]], .panop .mul [vv fgaL, .const 32]]

def fgaBody : ProgHOL 64 := prologue fgaLocals
  (.seq (.assign .local fgaF (.load .one (.op .add [vv fgaS, .const 56])))
  (.ite (.cmp .notEqual (vv fgaF) (.const 0))
    (.seq (.assign .local fgaB (.load .one (.op .add [vv fgaS, .const 64])))
    (.seq (.assign .local fgaQ (.load .one (.op .add [vv fgaB, .op .add [.panop .mul [vv fgaI, .const 8], .const 8]])))
    (.seq (.assign .local fgaW (.load .one (.op .add [vv fgaQ, .const 80])))
      (.return (vv fgaW)))))
    (.seq (.assign .local fgaP (.load .one (.op .add [vv fgaS, .const 48])))
    (.seq (.assign .local fgaL (.load .one (.op .add [vv fgaS, .const 40])))
    (.seq (.assign .local fgaM (.load .one (vv fgaS)))
    (.seq (.assign .local fgaK (.load .one (vv fgaM)))
    (.seq (.assign .local fgaQ (.load .one (.op .add [vv fgaM, .op .add [.panop .mul [vv fgaI, .const 8], .const 8]])))
    (.seq (.assign .local fgaNi (.load .one (.op .add [vv fgaQ, .const 16])))
    (.seq (.assign .local fgaC (.load .one (.op .add [vv fgaQ, .const 24])))
    (.seq (.assign .local fgaN (.load .one (vv fgaC)))
    (.ite (.cmp .equal (vv fgaN) (.const 1))
      (.seq (.assign .local fgaNf (.load .one (.op .add [vv fgaC, .const 16])))
        (.return (.op .add [fgaBase, .op .add [
          .panop .mul [.op .and [.op .and [.cmp .equal (vv fgaK) (.const 1), vv fgaP], .cmp .equal (vv fgaNf) (.const 0)],
            .const 4],
          .panop .mul [.cmp .equal (vv fgaNi) (.const 0), .const 24]]])))
      (.return fgaBase))))))))))))

section
variable {σ : Type}

theorem fga_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ fgaLocals → (ctxEnv C ++ fgaParams.zip vals).get x = none :=
  Knot.params_none C fgaLocals fgaParams vals (by decide) (by decide)

/-- A read-only flags word. -/
def PostFga (C : Ctx) (s : AState) (f : ConLeche.IndFlags) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ w = flagW f ∧ SR C s st

theorem postFga_locals (C : Ctx) (s : AState) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostFga C s a w s' st → PostFga C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

theorem ptrs_len {α : Type} {C : Ctx} {H : List (BitVec 64)} {o : Nat} {Rep : Nat → α → Prop} {xs : List α}
    (h : PtrsRep C H o Rep xs) (hH : H.length ≤ C.HN) (hlay : C.HB.toNat + 8 * C.HN < 2 ^ 64) : xs.length < 2 ^ 61 := by
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · omega
  · obtain ⟨o', h1, -⟩ := h.2 (xs.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp h1).1; omega

theorem ctors_len {C : Ctx} {H : List (BitVec 64)} {o : Nat} {cs : List (IConstantVal × Nat)}
    (h : CtorsRep C H o cs) (hH : H.length ≤ C.HN) (hlay : C.HB.toNat + 8 * C.HN < 2 ^ 64) : cs.length < 2 ^ 61 := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · omega
  · obtain ⟨o', h1, -⟩ := h.2 (cs.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp h1).1; omega

theorem flagW_base (p l : Bool) : (1 : BitVec 64) + boolW p * 2 + boolW l * 32 =
    flagW ⟨p, false, false, false, l⟩ := by cases p <;> cases l <;> decide

theorem flagW_full (p l k1 z zi : Bool) : (1 : BitVec 64) + boolW p * 2 + boolW l * 32 +
    (((boolW k1 &&& boolW p) &&& boolW z) * 4 + boolW zi * 24) =
    flagW ⟨p, k1 && p && z, zi, zi, l⟩ := by
  cases p <;> cases l <;> cases k1 <;> cases z <;> cases zi <;> decide

set_option maxHeartbeats 4000000 in
/-- **`flagsAt`** at a member. -/
theorem fga_spec (C : Ctx) (hok : CtxOK C) (p : BlockShape) (osh : Nat) (hsh : ShapeRep C C.H osh p) (i : Nat)
    (hi : i < p.members.length) (hni : ∀ ms, p.members[i]? = some ms → ms.nIdx < 2 ^ 64) (s : AState) :
    SpecR (σ := σ) (Pre C s (fgaParams.zip [cellA C osh, BitVec.ofNat 64 i])) fgaBody s (pure (p.flagsAt i))
      (PostFga C s) := by
  obtain ⟨⟨om, hom, hM⟩, -, -, -, -, hlg, hip, ⟨fw, bw, hfw, hbw, hfl⟩⟩ := hsh
  refine specR_prologue (postFga_locals C s) (fga_none C _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  have hml := ptrs_len hM hHN' (by have := hok.heapLay; omega)
  refine UD.specR_heapLoadI' (C := C) fgaF _ (osh + 7) _ hfw (by decide)
    (by simp +decide [sev, Env.get, fgaParams, ctxEnv]; exact cellA_add_ofNat C osh 7) ?_
  cases hpf : p.flags with
  | some fl =>
    rw [hpf] at hfl
    obtain ⟨rfl, hll, ob, rfl, hcell⟩ := hfl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨oi, h1, h2⟩ := hcell i (by omega)
    refine UD.specR_heapLoadI' (C := C) fgaB _ (osh + 8) _ hbw (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgaParams, ctxEnv]; exact cellA_add_ofNat C osh 8) ?_
    refine UD.specR_heapLoadI' (C := C) fgaQ _ (ob + 1 + i) _ h1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgaParams, ctxEnv]; exact cellA_mulIdx C ob i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) fgaW _ (oi + 10) _ h2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 10) ?_
    have he : p.flagsAt i = fl[i]'(by omega) := by
      simp only [BlockShape.flagsAt, hpf]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [he]
    exact specR_returnI _ _ (by simp [Env.get_cons]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | none =>
    rw [hpf] at hfl
    obtain rfl : fw = 0 := hfl
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    obtain ⟨oi, h1, -, -, h3, ol, h4, hcr⟩ := hM.2 i hi
    have hcl := ctors_len hcr hHN' (by have := hok.heapLay; omega)
    have hnii := hni _ (List.getElem?_eq_getElem hi)
    refine UD.specR_heapLoadI' (C := C) fgaP _ (osh + 6) _ hip (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgaParams, ctxEnv]; exact cellA_add_ofNat C osh 6) ?_
    refine UD.specR_heapLoadI' (C := C) fgaL _ (osh + 5) _ hlg (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgaParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
    refine UD.specR_heapLoadI' (C := C) fgaM _ osh _ hom (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgaParams, ctxEnv]) ?_
    refine UD.specR_heapLoadI' (C := C) fgaK (vv fgaM) om _ hM.1 (by decide) (by simp [sev, Env.get_cons]) ?_
    refine UD.specR_heapLoadI' (C := C) fgaQ _ (om + 1 + i) _ h1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgaParams, ctxEnv]; exact cellA_mulIdx C om i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) fgaNi _ (oi + 2) _ h3 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 2) ?_
    refine UD.specR_heapLoadI' (C := C) fgaC _ (oi + 3) _ h4 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 3) ?_
    refine UD.specR_heapLoadI' (C := C) fgaN (vv fgaC) ol _ hcr.1 (by decide) (by simp [sev, Env.get_cons]) ?_
    have hfa : p.flagsAt i = p.derivedFlags i := by simp only [BlockShape.flagsAt, hpf]
    rw [hfa]
    have hmi : p.members[i]? = some p.members[i] := List.getElem?_eq_getElem hi
    by_cases hc1 : p.members[i].ctors.length = 1
    · obtain ⟨c, hc⟩ : ∃ c, p.members[i].ctors = [c] := by
        match hh : p.members[i].ctors, hc1 with
        | [c], _ => exact ⟨c, rfl⟩
      refine specR_ifI _ 1 ((sev_eqNatB (x := p.members[i].ctors.length) (y := 1) (by omega) (by decide)
          (by simp [sev, Env.get_cons]) rfl).trans (by simp [hc1, boolW])) (fun _ => ?_) (fun h => absurd h (by decide))
      obtain ⟨occ, -, -, hnf, hnfb⟩ := hcr.2 0 (by omega)
      refine UD.specR_heapLoadI' (C := C) fgaNf _ (ol + 2 + 2 * 0) _ hnf (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ol 2) ?_
      have hd : p.derivedFlags i = ⟨p.isProp, (p.members.length == 1) && p.isProp && (c.2 == 0),
          p.members[i].nIdx == 0, p.members[i].nIdx == 0, p.large⟩ := by
        simp only [BlockShape.derivedFlags, hmi, hc]
        cases (p.members.length == 1) <;> cases p.isProp <;> simp
      have hc0 : p.members[i].ctors[0]'(by omega) = c := by simp [hc]
      rw [hc0] at hnfb
      rw [hd]
      refine specR_returnI _ _ ?_ (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      rw [← flagW_full]
      have hnf0 : BitVec.ofNat 64 (p.members[i].ctors[0]'(by omega)).2 = BitVec.ofNat 64 c.2 := by rw [hc0]
      refine sev_addE (sev_addE (sev_addE rfl (sev_mulE (by simp +decide [sev, Env.get_cons]) rfl))
        (sev_mulE (by simp +decide [sev, Env.get_cons]) rfl)) (sev_addE (sev_mulE (sev_andE (sev_andE
          (sev_eqNatB (x := p.members.length) (y := 1) (by omega) (by decide) (by simp +decide [sev, Env.get_cons]) rfl)
          (by simp +decide [sev, Env.get_cons])) (sev_eqNatB (x := c.2) (y := 0) (by omega) (by decide)
            (by simp +decide [sev, Env.get_cons, hc]) rfl)) rfl)
        (sev_mulE (sev_eqNatB (x := p.members[i].nIdx) (y := 0) (by omega) (by decide)
          (by simp +decide [sev, Env.get_cons]) rfl) rfl))
    · refine specR_ifI _ 0 ((sev_eqNatB (x := p.members[i].ctors.length) (y := 1) (by omega) (by decide)
          (by simp [sev, Env.get_cons]) rfl).trans (by simp [hc1, boolW])) (fun h => absurd rfl h) (fun _ => ?_)
      have hd : p.derivedFlags i = ⟨p.isProp, false, false, false, p.large⟩ := by
        simp only [BlockShape.derivedFlags, hmi]
        rcases hh : p.members[i].ctors with _ | ⟨c, _ | ⟨c', cs⟩⟩
        · simp
        · rw [hh] at hc1; simp at hc1
        · simp
      rw [hd]
      exact specR_returnI _ _ (sev_addE (sev_addE rfl (sev_mulE (by simp +decide [sev, Env.get_cons]) rfl))
        (sev_mulE (by simp +decide [sev, Env.get_cons]) rfl))
        (fun t ht => ⟨rfl, flagW_base _ _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A call of a read-only procedure whose answer is the word `v`: the heap, the state and the memory stay. -/
theorem specR_callRdI {α β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (x f : MlS) (ps : List MlS)
    (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64)) (r : α) (v : BitVec 64)
    (hnd : ps.Nodup) (hl : vs.length = ps.length) (hx : x ∈ D)
    (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hB : SpecR (σ := σ) (Pre (ctxH C H) s (ps.zip vs)) B s (pure r)
      (fun _ w s' st => s' = s ∧ w = v ∧ SR (ctxH C H) s st))
    (hk : SpecR (Inv (ctxH C H) s ((x, v) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s m R := by
  refine specR_congr (m' := (pure r : AM α) >>= fun _ => m) (by simp only [pure_bind]) ?_
  refine specR_callNIH (C := ctxH C H) x f ps es B vs hnd hl hx hC hes
    (fun _ w s' st => s' = s ∧ w = v ∧ SR (ctxH C H) s st) (fun _ w s' H' => s' = s ∧ w = v ∧ H' = H)
    (fun a w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h1, h2, rfl⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps _ hl hlk) hB)
    (fun a w s' H' _ ⟨h1, h2, h3⟩ => ?_)
  subst h1 h2 h3
  exact hk

/-- The call of `flagsAt`. -/
theorem specR_callFgaI {β : Type} {C : Ctx} (hok : CtxOK C)
    (hc : C.code.lookup fFga = some (fgaParams.map (fun p => (p, ShapeHOL.one)), fgaBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (x : MlS) (e₁ e₂ : ExpHOL 64)
    (p : BlockShape) (osh : Nat) (hsh : ShapeRep C H osh p) (i : Nat) (hi : i < p.members.length)
    (hni : ∀ ms, p.members[i]? = some ms → ms.nIdx < 2 ^ 64) (hx : x ∈ D)
    (g₁ : sev Γ e₁ = some (cellA C osh)) (g₂ : sev Γ e₂ = some (BitVec.ofNat 64 i))
    (hk : SpecR (Inv (ctxH C H) s ((x, flagW (p.flagsAt i)) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) fFga [e₁, e₂]) rest) s m R := by
  refine specR_callRdI H x fFga fgaParams [e₁, e₂] fgaBody [cellA C osh, BitVec.ofNat 64 i] (p.flagsAt i)
    (flagW (p.flagsAt i)) (by decide) rfl hx hc ⟨g₁, g₂, trivial⟩ ?_ hk
  refine specR_mono (specR_run (fga_spec (ctxH C H) (ctxOK_H hok H) p osh hsh i hi hni s)) (fun _ h => h) ?_
  intro a w s' st ⟨hr, h1, h2, h3⟩
  obtain ⟨rfl, -⟩ := AM.pure_ok hr
  exact ⟨h1, h2, h3⟩

/-! ## `boundedProp` -/

def bdpS := ofString "bdp_s"
def bdpP := ofString "bdp_p"
def bdpL := ofString "bdp_l"
def bdpF := ofString "bdp_f"
def fBdp := ofString "boundedProp"

def bdpParams : List MlS := [bdpS]
def bdpLocals : List MlS := [bdpP, bdpL, bdpF]

def bdpBody : ProgHOL 64 := prologue bdpLocals
  (.seq (.assign .local bdpP (.load .one (.op .add [vv bdpS, .const 48])))
  (.seq (.assign .local bdpL (.load .one (.op .add [vv bdpS, .const 40])))
  (.seq (.call (some (some (.local, bdpF), none)) fFga [vv bdpS, .const 0])
    (.return (.op .and [.op .and [vv bdpP, .cmp .equal (vv bdpL) (.const 0)],
      .cmp .equal (.op .and [vv bdpF, .const 2]) (.const 0)])))))

/-- A read-only truth value. -/
def PostRd (C : Ctx) (s : AState) (b : Bool) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ w = boolW b ∧ SR C s st

theorem postRd_locals (C : Ctx) (s : AState) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRd C s a w s' st → PostRd C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

theorem bdp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bdpLocals → (ctxEnv C ++ bdpParams.zip vals).get x = none :=
  Knot.params_none C bdpLocals bdpParams vals (by decide) (by decide)

/-- The two code entries `boundedProp` runs. -/
structure BDPCodes (C : Ctx) : Prop where
  fga : C.code.lookup fFga = some (fgaParams.map (fun p => (p, ShapeHOL.one)), fgaBody, .one)
  self : C.code.lookup fBdp = some (bdpParams.map (fun p => (p, ShapeHOL.one)), bdpBody, .one)

/-- **`boundedProp`** at a nonempty block. -/
theorem bdp_spec (C : Ctx) (hok : CtxOK C) (hc : BDPCodes C) (p : BlockShape) (osh : Nat)
    (hsh : ShapeRep C C.H osh p) (hne : 0 < p.members.length)
    (hni : ∀ ms, p.members[0]? = some ms → ms.nIdx < 2 ^ 64) (s : AState) :
    SpecR (σ := σ) (Pre C s (bdpParams.zip [cellA C osh])) bdpBody s (pure p.boundedProp) (PostRd C s) := by
  refine specR_prologue (postRd_locals C s) (bdp_none C _) ?_
  have hlg := hsh.2.2.2.2.2.1
  have hip := hsh.2.2.2.2.2.2.1
  refine UD.specR_heapLoadI' (C := C) bdpP _ (osh + 6) _ hip (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, bdpParams, ctxEnv]; exact cellA_add_ofNat C osh 6) ?_
  refine UD.specR_heapLoadI' (C := C) bdpL _ (osh + 5) _ hlg (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, bdpParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
  refine specR_callFgaI hok hc.fga C.H bdpF (vv bdpS) (.const 0) p osh hsh 0 hne hni (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, bdpParams, ctxEnv]) rfl ?_
  refine specR_returnI _ (boolW p.boundedProp) ?_ (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  have hb : p.boundedProp = ((p.isProp && !p.large) && !(p.flagsAt 0).isImpredicative) := by
    unfold BlockShape.boundedProp
    cases p.isProp <;> cases p.large <;> cases (p.flagsAt 0).isImpredicative <;> rfl
  rw [hb]
  exact sev_andB (sev_andB (by simp +decide [sev, Env.get_cons]) (sev_notB (by simp +decide [sev, Env.get_cons])))
    (sev_flagF (w := flagW (p.flagsAt 0)) (by simp +decide [sev, Env.get_cons]) (by decide) (flagW_imp _))

/-- The call of `boundedProp`. -/
theorem specR_callBdpI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : BDPCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (x : MlS) (e₁ : ExpHOL 64)
    (p : BlockShape) (osh : Nat) (hsh : ShapeRep C H osh p) (hne : 0 < p.members.length)
    (hni : ∀ ms, p.members[0]? = some ms → ms.nIdx < 2 ^ 64) (hx : x ∈ D)
    (g₁ : sev Γ e₁ = some (cellA C osh))
    (hk : SpecR (Inv (ctxH C H) s ((x, boolW p.boundedProp) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) fBdp [e₁]) rest) s m R := by
  refine specR_callRdI H x fBdp bdpParams [e₁] bdpBody [cellA C osh] p.boundedProp (boolW p.boundedProp) (by decide) rfl
    hx hc.self ⟨g₁, trivial⟩ ?_ hk
  refine specR_mono (specR_run (bdp_spec (ctxH C H) (ctxOK_H hok H) ⟨hc.fga, hc.self⟩ p osh hsh hne hni s)) (fun _ h => h) ?_
  intro a w s' st ⟨hr, h1, h2, h3⟩
  obtain ⟨rfl, -⟩ := AM.pure_ok hr
  exact ⟨h1, h2, h3⟩

/-! ## `noRules` -/

/-- `noRules` as a test on the shape's cells `flagged` and `large`. -/
def nrlE (fg lg : ExpHOL 64) : ExpHOL 64 := .op .and [.cmp .notEqual fg (.const 0), .cmp .equal lg (.const 0)]

theorem noRules_eq (p : BlockShape) : p.noRules = (p.flags.isSome && !p.large) := by
  unfold BlockShape.noRules; cases p.flags <;> cases p.large <;> rfl

theorem sev_nrlE {Γ : Env} {fg lg : ExpHOL 64} {p : BlockShape} (h1 : sev Γ fg = some (boolW p.flags.isSome))
    (h2 : sev Γ lg = some (boolW p.large)) : sev Γ (nrlE fg lg) = some (boolW p.noRules) := by
  rw [noRules_eq]; simp only [nrlE, sev, h1, h2]
  cases p.flags.isSome <;> cases p.large <;> simp +decide

end

end ConPanqueque.T.Ind
