import ConPanqueque.T.Decl.NatPin
import ConPanqueque.T.Decl.OpAt
import ConPanqueque.T.Decl.DmSel
import ConPanqueque.Prelude.PinsDec
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The pin sets in the value heap (`decSetsI`)

The program decodes the pin file's records (the registry's slots after the prelude's) into `SetsRep` cells:
each record's role (`roleBody`, `pRole`), the scans (`skipBody`, `skipNBody`), the proof and type-pin lists
(`prfsBody`, `tpsBody`), the operations (`opsBody`) and the sets (`setsBody`).  All of it reads the store and
the heap only; the twin does not run it (`pure`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc
open ConPanqueque.Prelude (pRole tyOf tpOf skipI skipNI rangeTy rangeTp decOpsE decSetsI strLit roleOfStr)

/-- A record at heap index `o`, as far as the decoding reads it. -/
def RecRd (C : Ctx) (H : List (BitVec 64)) (o : Nat) (d : IDeclaration) : Prop :=
  ∃ tg, H[o]? = some tg ∧
    (tg = 3 → ∃ cv v ol, d = .opaqueDecl cv v ∧ H[o + 1]? = some (Enc.idxW cv.name) ∧
      H[o + 2]? = some (cellA C ol) ∧ H[o + 3]? = some (Enc.idxW cv.type) ∧
      BlkAt H ol (cv.levelParams.map Enc.idxW) ∧ cv.levelParams.length < 2 ^ 59) ∧
    (tg ≠ 3 → ∀ cv v, d ≠ .opaqueDecl cv v)

/-- The pin records' slots: record `k` at the word `H[ob + 1 + k]`. -/
def RegRd (C : Ctx) (H : List (BitVec 64)) (ob : Nat) (ds : List IDeclaration) : Prop :=
  ∀ k (hk : k < ds.length), ∃ o, H[ob + 1 + k]? = some (cellA C o) ∧ RecRd C H o ds[k]

theorem recRd_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {d : IDeclaration}
    (h : RecRd C H o d) : RecRd C H' o d := by
  obtain ⟨tg, h0, h1, h2⟩ := h
  refine ⟨tg, get_prefix h0 hp, fun e => ?_, h2⟩
  obtain ⟨cv, v, ol, rfl, g1, g2, g3, g4, g5⟩ := h1 e
  exact ⟨cv, v, ol, rfl, get_prefix g1 hp, get_prefix g2 hp, get_prefix g3 hp, blkAt_mono g4 hp, g5⟩

theorem regRd_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {ob : Nat} {ds : List IDeclaration}
    (h : RegRd C H ob ds) : RegRd C H' ob ds := fun k hk => by
  obtain ⟨o, h1, h2⟩ := h k hk
  exact ⟨o, get_prefix h1 hp, recRd_mono hp h2⟩

/-- A record whose role is not `0` is an opaque one at tag `3`. -/
theorem recRd_opq {C : Ctx} {H : List (BitVec 64)} {o : Nat} {d : IDeclaration} (st : EStore) (h : RecRd C H o d)
    (hr : pRole st d ≠ 0) : H[o]? = some 3 ∧ ∃ cv v ol, d = .opaqueDecl cv v ∧ H[o + 1]? = some (Enc.idxW cv.name) ∧
      H[o + 2]? = some (cellA C ol) ∧ H[o + 3]? = some (Enc.idxW cv.type) ∧
      BlkAt H ol (cv.levelParams.map Enc.idxW) ∧ cv.levelParams.length < 2 ^ 59 := by
  obtain ⟨tg, h0, h1, h2⟩ := h
  by_cases e : tg = 3
  · subst e; exact ⟨h0, h1 rfl⟩
  · exfalso
    cases d with
    | opaqueDecl cv v => exact h2 e cv v rfl
    | _ => exact hr (by simp [pRole])

/-! ## Words and strings -/

theorem ofNat_eq_small (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; rw [h]

theorem eqN_w (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL Cmp.equal (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true
      then (1#64 : BitVec 64) else 0#64) = boolW (a == b) := by
  by_cases h : a = b
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h ((ofNat_eq_small a b ha hb).mp e)
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW, this, h]

theorem neN_w (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL Cmp.notEqual (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true
      then (1#64 : BitVec 64) else 0#64) = boolW (a != b) := by
  by_cases h : a = b
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h ((ofNat_eq_small a b ha hb).mp e)
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW, this, h]

theorem boolW_ne0 {b : Bool} (h : boolW b ≠ 0) : b = true := by cases b <;> simp_all [boolW]
theorem boolW_eq0 {b : Bool} (h : boolW b = 0) : b = false := by cases b <;> simp_all [boolW]

theorem strW_tc : strW "tc" = [116, 99] := by decide
theorem strW_pin : strW "pin" = [112, 105, 110] := by decide
theorem strW_proof : strW "proof" = [112, 114, 111, 111, 102] := by decide
theorem strW_tpin : strW "tpin" = [116, 112, 105, 110] := by decide

theorem rv0 (L : List (BitVec 64)) (n : Nat) (h1 : L ≠ [116, 99]) (h2 : L ≠ [112, 105, 110])
    (h3 : L ≠ [112, 114, 111, 111, 102]) (h4 : L ≠ [116, 112, 105, 110]) :
    (if L = [116, 99] ∧ n = 0 then 1 else if L = [112, 105, 110] ∧ n = 0 then 2
    else if L = [112, 114, 111, 111, 102] ∧ n = 0 then 3 else if L = [116, 112, 105, 110] ∧ n = 1 then 4
    else 0) = 0 := by
  rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), if_neg (fun h => h3 h.1), if_neg (fun h => h4 h.1)]

/-- `roleOfStr` by the string's words. -/
theorem roleOfStr_w (x : String) (n : Nat) : roleOfStr x n =
    if strW x = [116, 99] ∧ n = 0 then 1 else if strW x = [112, 105, 110] ∧ n = 0 then 2
    else if strW x = [112, 114, 111, 111, 102] ∧ n = 0 then 3 else if strW x = [116, 112, 105, 110] ∧ n = 1 then 4
    else 0 := by
  have e1 : (strW x = [116, 99]) ↔ x = "tc" := ⟨fun h => strW_inj (h.trans strW_tc.symm), fun h => h ▸ strW_tc⟩
  have e2 : (strW x = [112, 105, 110]) ↔ x = "pin" :=
    ⟨fun h => strW_inj (h.trans strW_pin.symm), fun h => h ▸ strW_pin⟩
  have e3 : (strW x = [112, 114, 111, 111, 102]) ↔ x = "proof" :=
    ⟨fun h => strW_inj (h.trans strW_proof.symm), fun h => h ▸ strW_proof⟩
  have e4 : (strW x = [116, 112, 105, 110]) ↔ x = "tpin" :=
    ⟨fun h => strW_inj (h.trans strW_tpin.symm), fun h => h ▸ strW_tpin⟩
  simp only [roleOfStr, e1, e2, e3, e4]

/-! ## A record's role -/

def rlB := ofString "rl_b"
def rlJ := ofString "rl_j"
def rlQ := ofString "rl_q"
def rlT := ofString "rl_t"
def rlL := ofString "rl_l"
def rlC := ofString "rl_c"
def rlX := ofString "rl_x"
def fRole := ofString "pinRecRole"
def rlParams : List MlS := [rlB, rlJ]
def rlLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, rlQ, rlT, rlL, rlC, rlX]

/-- Slot `j` of the block at `b`: `b + 8 j + 8`. -/
def slotE (b j : MlS) : ExpHOL 64 := .op .add [vv b, .op .add [.panop .mul [vv j, .const 8], .const 8]]

def chkB (i b : Nat) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local rlX (.load .one (.op .add [vv lRp, .const (BitVec.ofNat 64 (8 * i))]))) <|
  .ite (.cmp .notEqual (vv rlX) (.const (BitVec.ofNat 64 b))) (.return (.const 0)) k

def retIf (n r : Nat) : ProgHOL 64 :=
  .ite (.cmp .equal (vv rlC) (.const (BitVec.ofNat 64 n))) (.return (.const (BitVec.ofNat 64 r))) (.return (.const 0))

def roleBody : ProgHOL 64 := prologue rlLocals <|
  .seq (.assign .local rlQ (.load .one (slotE rlB rlJ))) <|
  .seq (.assign .local rlT (.load .one (vv rlQ))) <|
  .ite (.cmp .notEqual (vv rlT) (.const 3)) (.return (.const 0)) <|
  .seq (.assign .local rlL (.load .one (.op .add [vv rlQ, .const 16]))) <|
  .seq (.assign .local rlC (.load .one (vv rlL))) <|
  .seq (.assign .local lFl (vv lFln)) <|
  .seq (.assign .local lDh (.load .one (.op .add [vv rlQ, .const 8]))) <|
  .seq nViewP <|
  .ite (.cmp .notEqual (vv lDg) (.const 1)) (.return (.const 0)) <|
  .seq (.assign .local rlX (.load .one (vv lRp))) <|
  .ite (.cmp .notEqual (vv rlX) (.const 0)) (.return (.const 0)) <|
  .ite (.cmp .equal (vv lRn) (.const (BitVec.ofNat 64 3))) (chkB 1 116 <| chkB 2 99 <| retIf 0 1) <|
  .ite (.cmp .equal (vv lRn) (.const (BitVec.ofNat 64 4))) (chkB 1 112 <| chkB 2 105 <| chkB 3 110 <| retIf 0 2) <|
  .ite (.cmp .equal (vv lRn) (.const (BitVec.ofNat 64 6)))
    (chkB 1 112 <| chkB 2 114 <| chkB 3 111 <| chkB 4 111 <| chkB 5 102 <| retIf 0 3) <|
  .ite (.cmp .equal (vv lRn) (.const (BitVec.ofNat 64 5))) (chkB 1 116 <| chkB 2 112 <| chkB 3 105 <| chkB 4 110 <| retIf 1 4) <|
  .return (.const 0)

theorem strW_len (x : String) : (strW x).length = x.toByteArray.data.toList.length := by simp [strW]

section
variable {σ : Type}

/-- The `n`th byte word of a string, read off the name row. -/
theorem row_byte (P : BitVec 64) (p : NIdx) (x : String) (M : Mem) (i : Nat) (hi : i < (strW x).length) :
    (P + BitVec.ofNat 64 (8 * (i + 1)), (strW x)[i]) ∈ wordsAt P (encNView (.str p x)) ++ M := by
  have h := wordsAt_get P (encNView (.str p x)) (i + 1) (by simp [encNView, Enc.encStr]; omega) M
  simpa [encNView, Enc.encStr] using h

theorem rl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rlLocals → (ctxEnv C ++ rlParams.zip vals).get x = none :=
  Knot.params_none C rlLocals rlParams vals (by decide) (by decide)

theorem byte_ne (l : List (BitVec 64)) (i : Nat) (hi : i < l.length) (b : Nat) (L : List (BitVec 64))
    (hne : l[i] ≠ BitVec.ofNat 64 b) (hL : ∀ (h : i < L.length), L[i] = BitVec.ofNat 64 b) : l ≠ L := by
  intro e; subst e; exact hne (hL hi)

/-- **A record's role.** -/
theorem role_spec (C : Ctx) (hok : CtxOK C) (s : AState) (ob : Nat) (ds : List IDeclaration)
    (hr : RegRd C C.H ob ds) (j : Nat) (hj : j < ds.length) (hjs : j < 2 ^ 61) :
    SpecR (σ := σ) (Pre C s (rlParams.zip [cellA C ob, BitVec.ofNat 64 j])) roleBody s
      (pure (pRole s.store ds[j])) (PostIx C) := by
  refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩) (rl_none C _) ?_
  have hret : ∀ (Γ : Env) (M : Mem) (n : Nat), n < 8 → n = pRole s.store ds[j] →
      SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ rlLocals)) (.return (.const (BitVec.ofNat 64 n))) s
        (pure (pRole s.store ds[j])) (PostIx C) :=
    fun Γ M n _ e => specR_returnI _ _ rfl (fun t ht => ⟨by rw [e], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  obtain ⟨o, hslot, tg, h0, h3, hn3⟩ := hr j hj
  refine UD.specR_heapLoadI' (C := C) rlQ _ (ob + 1 + j) _ hslot (by decide)
    (by simp +decide [sev, Env.get, rlParams, ctxEnv, slotE]; exact cellA_idx C ob j) ?_
  refine UD.specR_heapLoadI' (C := C) rlT (vv rlQ) o _ h0 (by decide) (by simp +decide [sev, Env.get] <;> rfl) ?_
  by_cases htg : tg = 3
  swap
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; first | exact htg | simpa using htg) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine hret _ _ 0 (by decide) ?_
    cases hd : ds[j] with
    | opaqueDecl cv v => exact absurd hd (hn3 htg cv v)
    | _ => simp [pRole]
  subst htg
  obtain ⟨cv, v, ol, hd, g1, g2, g3, g4, g5⟩ := h3 rfl
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
    (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := C) rlL _ (o + 2) _ g2 (by decide)
    (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C o 2) ?_
  refine UD.specR_heapLoadI' (C := C) rlC (vv rlL) ol _ (by simpa using g4.1) (by decide)
    (by simp +decide [sev, Env.get] <;> rfl) ?_
  refine specR_assignI lFl (vv lFln) C.FLn (by decide) (by simp +decide [sev, Env.get, ctxEnv] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := C) lDh _ (o + 1) _ g1 (by decide)
    (by simp +decide [sev, Env.get]; exact cellA_add8 C o) ?_
  have hval : pRole s.store ds[j] = pRole s.store (.opaqueDecl cv v) := by rw [hd]
  rw [hval]
  rw [hval] at hret
  refine specR_nviewPI cv.name (by simp +decide [Env.get]) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv] <;> rfl)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ (fun vw P hv htn hlen => ?_)
  have hnL : cv.levelParams.length < 2 ^ 59 := g5
  cases vw with
  | anonymous =>
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, NNodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => hret _ _ 0 (by decide) (by simp [pRole, hv])) (fun h => absurd h (by decide))
  | num p k =>
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, NNodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => hret _ _ 0 (by decide) (by simp [pRole, hv])) (fun h => absurd h (by decide))
  | str p x =>
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, NNodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_loadI' rlX (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW p) (by decide) (by simp) (by simp)
      (by simpa [encNView, Enc.encStr] using wordsAt_mem0 P (Enc.idxW p) (strW x) []) ?_
    by_cases hp0 : Enc.idxW p = 0
    swap
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hp0)
        (fun _ => hret _ _ 0 (by decide) (by simp only [pRole, hv]; rw [if_neg hp0])) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hp0])
      (fun h => absurd rfl h) (fun _ => ?_)
    have hpr : pRole s.store (.opaqueDecl cv v) = roleOfStr x cv.levelParams.length := by simp [pRole, hv, hp0]
    rw [hpr, roleOfStr_w]
    rw [hpr, roleOfStr_w] at hret
    set L := strW x with hLdef
    have hlenL : (encNView (.str p x)).length = 1 + L.length := by simp [encNView, Enc.encStr, hLdef]; omega
    have hLs : L.length < 2 ^ 61 := by rw [hlenL] at hlen; omega
    have hrn : ∀ k, k < 2 ^ 60 → (BitVec.ofNat 64 (encNView (.str p x)).length = BitVec.ofNat 64 k ↔
        L.length + 1 = k) := fun k hk => by
      rw [hlenL, ofNat_eq_small _ _ (by omega) (by omega)]; omega
    have hc : ∀ n, n < 2 ^ 59 → (BitVec.ofNat 64 cv.levelParams.length = BitVec.ofNat 64 n ↔
        cv.levelParams.length = n) := fun n hn => ofNat_eq_small _ _ (by omega) (by omega)
    -- the byte checks
    have hb : ∀ (Γ : Env) (M' : Mem) (i b : Nat) (hi : i < L.length) (k : ProgHOL 64) (r : Nat),
        Γ.get lRp = some P → (∀ a w, (a, w) ∈ wordsAt P (encNView (.str p x)) → (a, w) ∈ M') → b < 256 →
        (L[i] ≠ BitVec.ofNat 64 b → r = 0) →
        (L[i] = BitVec.ofNat 64 b → SpecR (σ := σ) (Inv C s ((rlX, L[i]) :: Γ) M' (ctxLocals ++ rlLocals)) k s
          (pure r) (PostIx C)) →
        SpecR (σ := σ) (Inv C s Γ M' (ctxLocals ++ rlLocals)) (chkB (i + 1) b k) s (pure r) (PostIx C) := by
      intro Γ M' i b hi k r gP hM hb256 h0 hk
      unfold chkB
      refine specR_loadI' rlX _ (P + BitVec.ofNat 64 (8 * (i + 1))) _ L[i] (by decide) (by simp [sev, gP]) rfl
        (hM _ _ (by simpa using row_byte P p x [] i hi)) ?_
      by_cases e : L[i] = BitVec.ofNat 64 b
      · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e])
          (fun h => absurd rfl h) (fun _ => hk e)
      · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e])
          (fun _ => ?_) (fun h => absurd h (by decide))
        rw [h0 e]
        exact specR_returnI _ _ rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    -- the length dispatch
    have gP : ∀ (Γ : Env) (w : BitVec 64), Γ.get lRp = some P → Env.get ((rlX, w) :: Γ) lRp = some P := by
      intro Γ w g; simp +decide [Env.get_cons, g]
    have hM : ∀ a w, (a, w) ∈ wordsAt P (encNView (.str p x)) → (a, w) ∈ wordsAt P (encNView (.str p x)) ++ [] :=
      fun a w h => List.mem_append_left _ h
    have hnn : ∀ (T : List (BitVec 64)) (k : Nat), L.length = k → T.length ≠ k → L ≠ T :=
      fun T k h1 h2 e => h2 (by rw [← e]; exact h1)
    have eqc : ∀ k, k < 2 ^ 60 → (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL Cmp.equal
        (BitVec.ofNat 64 (encNView (.str p x)).length) (BitVec.ofNat 64 k) = true then (1#64 : BitVec 64) else 0#64) =
        boolW (L.length + 1 == k) := by
      intro k hk
      by_cases e : L.length + 1 = k
      · have := (hrn k hk).mpr e; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, e, boolW]
      · have : BitVec.ofNat 64 (encNView (.str p x)).length ≠ BitVec.ofNat 64 k := fun h => e ((hrn k hk).mp h)
        simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, e, boolW]
    have retc : ∀ (Γ : Env) (n r : Nat) (rv : Nat), n < 2 ^ 59 → r < 8 → Γ.get rlC = some (BitVec.ofNat 64 cv.levelParams.length) →
        (cv.levelParams.length = n → rv = r) → (cv.levelParams.length ≠ n → rv = 0) →
        SpecR (σ := σ) (Inv C s Γ (wordsAt P (encNView (.str p x)) ++ []) (ctxLocals ++ rlLocals)) (retIf n r) s
          (pure rv) (PostIx C) := by
      intro Γ n r rv hn hr8 gC h1 h2
      unfold retIf
      by_cases e : cv.levelParams.length = n
      · refine specR_ifI _ 1 (by simp only [sev, sev_vv, gC]; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e])
          (fun _ => ?_) (fun h => absurd h (by decide))
        rw [h1 e]; exact specR_returnI _ _ rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have : BitVec.ofNat 64 cv.levelParams.length ≠ BitVec.ofNat 64 n := fun h => e ((hc n hn).mp h)
        refine specR_ifI _ 0 (by simp only [sev, sev_vv, gC]; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this])
          (fun h => absurd rfl h) (fun _ => ?_)
        rw [h2 e]; exact specR_returnI _ _ rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ (boolW (L.length + 1 == 3)) (by simp +decide [sev, Env.get]; exact eqc 3 (by decide))
      (fun h => ?_) (fun h => ?_)
    · have hl : L.length = 2 := by have := boolW_ne0 h; simp at this; omega
      refine hb _ _ 0 116 (by omega) _ _ (by simp +decide [Env.get]) hM (by decide)
        (fun hne => rv0 L _ (byte_ne L 0 (by omega) 116 [116, 99] hne (fun _ => rfl)) (hnn [112, 105, 110] 2 hl (by decide)) (hnn [112, 114, 111, 111, 102] 2 hl (by decide)) (hnn [116, 112, 105, 110] 2 hl (by decide))) (fun e0 => ?_)
      refine hb _ _ 1 99 (by omega) _ _ (gP _ _ (by simp +decide [Env.get])) hM (by decide)
        (fun hne => rv0 L _ (byte_ne L 1 (by omega) 99 [116, 99] hne (fun _ => rfl)) (hnn [112, 105, 110] 2 hl (by decide)) (hnn [112, 114, 111, 111, 102] 2 hl (by decide)) (hnn [116, 112, 105, 110] 2 hl (by decide))) (fun e1 => ?_)
      have hL : L = [116, 99] := List.ext_getElem (by simp [hl]) (fun i h1 h2 => by
        rcases i with _ | _ | i
        · simpa using e0
        · simpa using e1
        · simp only [List.length_cons, List.length_nil] at h2; omega)
      exact retc _ 0 1 _ (by decide) (by decide) (by simp +decide [Env.get]) (fun e => by simp [hL, e])
        (fun e => by simp [hL, e])
    have hl3 : L.length ≠ 2 := by have := boolW_eq0 h; simp at this; omega
    refine specR_ifI _ (boolW (L.length + 1 == 4)) (by simp +decide [sev, Env.get]; exact eqc 4 (by decide))
      (fun h => ?_) (fun h => ?_)
    · have hl : L.length = 3 := by have := boolW_ne0 h; simp at this; omega
      have z : ∀ T : List (BitVec 64), T.length ≠ 3 → L ≠ T := fun T h => hnn T 3 hl h
      refine hb _ _ 0 112 (by omega) _ _ (by simp +decide [Env.get]) hM (by decide)
        (fun hne => rv0 L _ (z [116, 99] (by decide)) (byte_ne L 0 (by omega) 112 [112, 105, 110] hne (fun _ => rfl)) (z [112, 114, 111, 111, 102] (by decide)) (z [116, 112, 105, 110] (by decide))) (fun e0 => ?_)
      refine hb _ _ 1 105 (by omega) _ _ (gP _ _ (by simp +decide [Env.get])) hM (by decide)
        (fun hne => rv0 L _ (z [116, 99] (by decide)) (byte_ne L 1 (by omega) 105 [112, 105, 110] hne (fun _ => rfl)) (z [112, 114, 111, 111, 102] (by decide)) (z [116, 112, 105, 110] (by decide))) (fun e1 => ?_)
      refine hb _ _ 2 110 (by omega) _ _ (gP _ _ (gP _ _ (by simp +decide [Env.get]))) hM (by decide)
        (fun hne => rv0 L _ (z [116, 99] (by decide)) (byte_ne L 2 (by omega) 110 [112, 105, 110] hne (fun _ => rfl)) (z [112, 114, 111, 111, 102] (by decide)) (z [116, 112, 105, 110] (by decide))) (fun e2 => ?_)
      have hL : L = [112, 105, 110] := List.ext_getElem (by simp [hl]) (fun i h1 h2 => by
        rcases i with _ | _ | _ | i
        · simpa using e0
        · simpa using e1
        · simpa using e2
        · simp only [List.length_cons, List.length_nil] at h2; omega)
      exact retc _ 0 2 _ (by decide) (by decide) (by simp +decide [Env.get]) (fun e => by simp [hL, e])
        (fun e => by simp [hL, e])
    have hl4 : L.length ≠ 3 := by have := boolW_eq0 h; simp at this; omega
    refine specR_ifI _ (boolW (L.length + 1 == 6)) (by simp +decide [sev, Env.get]; exact eqc 6 (by decide))
      (fun h => ?_) (fun h => ?_)
    · have hl : L.length = 5 := by have := boolW_ne0 h; simp at this; omega
      have z : ∀ T : List (BitVec 64), T.length ≠ 5 → L ≠ T := fun T h => hnn T 5 hl h
      have zz : ∀ i b (hi : i < 5), (∀ (h : i < 5), ([112, 114, 111, 111, 102] : List (BitVec 64))[i]'(by simpa using h) = BitVec.ofNat 64 b) →
          L[i]'(by omega) ≠ BitVec.ofNat 64 b →
          (if L = [116, 99] ∧ cv.levelParams.length = 0 then 1 else if L = [112, 105, 110] ∧ cv.levelParams.length = 0 then 2
            else if L = [112, 114, 111, 111, 102] ∧ cv.levelParams.length = 0 then 3
            else if L = [116, 112, 105, 110] ∧ cv.levelParams.length = 1 then 4 else 0) = 0 := by
        intro i b hi hT hne
        exact rv0 L _ (z [116, 99] (by decide)) (z [112, 105, 110] (by decide))
          (byte_ne L i (by omega) b [112, 114, 111, 111, 102] hne (fun h => hT (by simpa using h))) (z [116, 112, 105, 110] (by decide))
      refine hb _ _ 0 112 (by omega) _ _ (by simp +decide [Env.get]) hM (by decide)
        (zz 0 112 (by decide) (fun _ => rfl)) (fun e0 => ?_)
      refine hb _ _ 1 114 (by omega) _ _ (gP _ _ (by simp +decide [Env.get])) hM (by decide)
        (zz 1 114 (by decide) (fun _ => rfl)) (fun e1 => ?_)
      refine hb _ _ 2 111 (by omega) _ _ (gP _ _ (gP _ _ (by simp +decide [Env.get]))) hM (by decide)
        (zz 2 111 (by decide) (fun _ => rfl)) (fun e2 => ?_)
      refine hb _ _ 3 111 (by omega) _ _ (gP _ _ (gP _ _ (gP _ _ (by simp +decide [Env.get])))) hM (by decide)
        (zz 3 111 (by decide) (fun _ => rfl)) (fun e3 => ?_)
      refine hb _ _ 4 102 (by omega) _ _ (gP _ _ (gP _ _ (gP _ _ (gP _ _ (by simp +decide [Env.get]))))) hM (by decide)
        (zz 4 102 (by decide) (fun _ => rfl)) (fun e4 => ?_)
      have hL : L = [112, 114, 111, 111, 102] := List.ext_getElem (by simp [hl]) (fun i h1 h2 => by
        rcases i with _ | _ | _ | _ | _ | i
        · simpa using e0
        · simpa using e1
        · simpa using e2
        · simpa using e3
        · simpa using e4
        · simp only [List.length_cons, List.length_nil] at h2; omega)
      exact retc _ 0 3 _ (by decide) (by decide) (by simp +decide [Env.get]) (fun e => by simp [hL, e])
        (fun e => by simp [hL, e])
    have hl6 : L.length ≠ 5 := by have := boolW_eq0 h; simp at this; omega
    refine specR_ifI _ (boolW (L.length + 1 == 5)) (by simp +decide [sev, Env.get]; exact eqc 5 (by decide))
      (fun h => ?_) (fun h => ?_)
    · have hl : L.length = 4 := by have := boolW_ne0 h; simp at this; omega
      have z : ∀ T : List (BitVec 64), T.length ≠ 4 → L ≠ T := fun T h => hnn T 4 hl h
      have zz : ∀ i b (hi : i < 4), (∀ (h : i < 4), ([116, 112, 105, 110] : List (BitVec 64))[i]'(by simpa using h) = BitVec.ofNat 64 b) →
          L[i]'(by omega) ≠ BitVec.ofNat 64 b →
          (if L = [116, 99] ∧ cv.levelParams.length = 0 then 1 else if L = [112, 105, 110] ∧ cv.levelParams.length = 0 then 2
            else if L = [112, 114, 111, 111, 102] ∧ cv.levelParams.length = 0 then 3
            else if L = [116, 112, 105, 110] ∧ cv.levelParams.length = 1 then 4 else 0) = 0 := by
        intro i b hi hT hne
        exact rv0 L _ (z [116, 99] (by decide)) (z [112, 105, 110] (by decide)) (z [112, 114, 111, 111, 102] (by decide))
          (byte_ne L i (by omega) b [116, 112, 105, 110] hne (fun h => hT (by simpa using h)))
      refine hb _ _ 0 116 (by omega) _ _ (by simp +decide [Env.get]) hM (by decide)
        (zz 0 116 (by decide) (fun _ => rfl)) (fun e0 => ?_)
      refine hb _ _ 1 112 (by omega) _ _ (gP _ _ (by simp +decide [Env.get])) hM (by decide)
        (zz 1 112 (by decide) (fun _ => rfl)) (fun e1 => ?_)
      refine hb _ _ 2 105 (by omega) _ _ (gP _ _ (gP _ _ (by simp +decide [Env.get]))) hM (by decide)
        (zz 2 105 (by decide) (fun _ => rfl)) (fun e2 => ?_)
      refine hb _ _ 3 110 (by omega) _ _ (gP _ _ (gP _ _ (gP _ _ (by simp +decide [Env.get])))) hM (by decide)
        (zz 3 110 (by decide) (fun _ => rfl)) (fun e3 => ?_)
      have hL : L = [116, 112, 105, 110] := List.ext_getElem (by simp [hl]) (fun i h1 h2 => by
        rcases i with _ | _ | _ | _ | i
        · simpa using e0
        · simpa using e1
        · simpa using e2
        · simpa using e3
        · simp only [List.length_cons, List.length_nil] at h2; omega)
      exact retc _ 1 4 _ (by decide) (by decide) (by simp +decide [Env.get]) (fun e => by simp [hL, e])
        (fun e => by simp [hL, e])
    have hl5 : L.length ≠ 4 := by have := boolW_eq0 h; simp at this; omega
    refine hret _ _ 0 (by decide) ?_
    exact (rv0 L _ (hnn [116, 99] L.length rfl (by simp; omega)) (hnn [112, 105, 110] L.length rfl (by simp; omega))
      (hnn [112, 114, 111, 111, 102] L.length rfl (by simp; omega)) (hnn [116, 112, 105, 110] L.length rfl (by simp; omega))).symm

end

/-! ## The scans -/

def pdB := ofString "pd_b"
def pdM := ofString "pd_m"
def pdJ := ofString "pd_j"
def pdE := ofString "pd_e"
def pdN := ofString "pd_n"
def pdR := ofString "pd_r"
def pdX := ofString "pd_x"
def pdY := ofString "pd_y"
def pdZ := ofString "pd_z"
def pdQ := ofString "pd_q"
def pdL := ofString "pd_l"
def pdP := ofString "pd_p"
def pdT := ofString "pd_t"
def pdO := ofString "pd_o"
def pdE1 := ofString "pd_e1"
def pdE2 := ofString "pd_e2"
def fSkip := ofString "pinSkip"
def fSkipN := ofString "pinSkipToTc"
def skParams : List MlS := [pdB, pdM, pdJ, pdR]
def sknParams : List MlS := [pdB, pdM, pdJ]

/-- The first index from `pdJ` (below `pdM`) whose role is not `pdR`. -/
def skipBody : ProgHOL 64 := prologue [pdX] <|
  .ite (.cmp .lower (vv pdJ) (vv pdM))
    (callX pdX fRole [vv pdB, vv pdJ] <|
     .ite (.cmp .notEqual (vv pdX) (vv pdR)) (.return (vv pdJ)) <|
     callX pdX fSkip [vv pdB, vv pdM, .op .add [vv pdJ, .const 1], vv pdR] (.return (vv pdX)))
    (.return (vv pdJ))

/-- The first index from `pdJ` (below `pdM`) whose role is `tc`. -/
def skipNBody : ProgHOL 64 := prologue [pdX] <|
  .ite (.cmp .lower (vv pdJ) (vv pdM))
    (callX pdX fRole [vv pdB, vv pdJ] <|
     .ite (.cmp .equal (vv pdX) (.const (BitVec.ofNat 64 1))) (.return (vv pdJ)) <|
     callX pdX fSkipN [vv pdB, vv pdM, .op .add [vv pdJ, .const 1]] (.return (vv pdX)))
    (.return (vv pdJ))

structure ScanCodes (C : Ctx) : Prop where
  role : C.code.lookup fRole = some (rlParams.map (fun p => (p, ShapeHOL.one)), roleBody, .one)
  skip : C.code.lookup fSkip = some (skParams.map (fun p => (p, ShapeHOL.one)), skipBody, .one)
  skipN : C.code.lookup fSkipN = some (sknParams.map (fun p => (p, ShapeHOL.one)), skipNBody, .one)

section
variable {σ : Type}

/-- `x := role(b, j)`. -/
theorem specR_roleI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : ScanCodes C) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (eb ej : ExpHOL 64) (ob : Nat) (ds : List IDeclaration) (hr : RegRd C C.H ob ds) (j : Nat)
    (hj : j < ds.length) (hjs : j < 2 ^ 61) (hx : x ∈ D)
    (heb : sev Γ eb = some (cellA C ob)) (hej : sev Γ ej = some (BitVec.ofNat 64 j))
    (hk : SpecR (Inv C s ((x, BitVec.ofNat 64 (pRole s.store ds[j])) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (callX x fRole [eb, ej] rest) s m R :=
  specR_callPure x fRole rlParams [eb, ej] roleBody [cellA C ob, BitVec.ofNat 64 j] (pRole s.store ds[j])
    (by decide) rfl hx hc.role ⟨heb, hej, trivial⟩ (PostIx C) (fun a w _ H' => H' = C.H ∧ w = BitVec.ofNat 64 a)
    (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rlParams _ rfl hlk) (role_spec C hok s ob ds hr j hj hjs))
    (fun w H' _ ⟨eH, hw⟩ => by subst eH; subst hw; exact hk)

theorem pRole_lt (st : EStore) (d : IDeclaration) : pRole st d < 8 := by
  unfold pRole; split
  · split
    · split
      · unfold roleOfStr; repeat' split
        all_goals decide
      · decide
    · decide
  · decide

/-- **The scan past role `r`.** -/
theorem skip_spec (C : Ctx) (hok : CtxOK C) (hc : ScanCodes C) (s : AState) (ob : Nat) (ds : List IDeclaration)
    (hr : RegRd C C.H ob ds) (hlen : ds.length < 2 ^ 61) (r : Nat) (hr8 : r < 8) :
    ∀ j, j ≤ ds.length → SpecR (σ := σ) (Pre C s (skParams.zip [cellA C ob, BitVec.ofNat 64 ds.length,
      BitVec.ofNat 64 j, BitVec.ofNat 64 r])) skipBody s (pure (skipI s.store ds r j)) (PostIx C) := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero =>
    intro hj
    have hje : j = ds.length := by omega
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [pdX] skParams _ (by decide) (by decide)) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, skParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j ds.length (by omega) (by omega)] <;> omega) (fun h => absurd rfl h) (fun _ => ?_)
    have e : skipI s.store ds r j = j := by unfold skipI; rw [dif_neg (by omega)]
    rw [e]
    exact specR_returnI _ _ (by simp +decide [sev, Env.get, skParams, ctxEnv]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro hj
    have hjl : j < ds.length := by omega
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [pdX] skParams _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, skParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j ds.length (by omega) (by omega), hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_roleI hok hc pdX (vv pdB) (vv pdJ) ob ds hr j hjl (by omega) (by decide)
      (by simp +decide [sev, Env.get, skParams, ctxEnv]) (by simp +decide [sev, Env.get, skParams, ctxEnv]) ?_
    have hrl := pRole_lt s.store ds[j]
    by_cases e : pRole s.store ds[j] = r
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, skParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) r (by omega) (by omega), e])
        (fun h => absurd rfl h) (fun _ => ?_)
      have es : skipI s.store ds r j = skipI s.store ds r (j + 1) := by
        conv_lhs => unfold skipI
        rw [dif_pos hjl, if_pos e]
      rw [es]
      refine specR_callPure (C := C) pdX fSkip skParams [vv pdB, vv pdM, .op .add [vv pdJ, .const 1], vv pdR] skipBody
        [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 r] (skipI s.store ds r (j + 1))
        (by decide) rfl (by decide) hc.skip
        ⟨by simp +decide [sev, Env.get, skParams, ctxEnv], by simp +decide [sev, Env.get, skParams, ctxEnv],
          by simp +decide [sev, Env.get, skParams, ctxEnv]; exact word_add1_eq j,
          by simp +decide [sev, Env.get, skParams, ctxEnv], trivial⟩
        (PostIx C) (fun a w _ H' => H' = C.H ∧ w = BitVec.ofNat 64 a)
        (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu skParams _ rfl hlk) (ih (j + 1) (by omega) (by omega)))
        (fun w H' _ ⟨eH, hw⟩ => ?_)
      subst eH; subst hw
      exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, skParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) r (by omega) (by omega), e])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have es : skipI s.store ds r j = j := by
        conv_lhs => unfold skipI
        rw [dif_pos hjl, if_neg e]
      rw [es]
      exact specR_returnI _ _ (by simp +decide [sev, Env.get, skParams, ctxEnv]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **The scan to the next `tc`.** -/
theorem skipN_spec (C : Ctx) (hok : CtxOK C) (hc : ScanCodes C) (s : AState) (ob : Nat) (ds : List IDeclaration)
    (hr : RegRd C C.H ob ds) (hlen : ds.length < 2 ^ 61) :
    ∀ j, j ≤ ds.length → SpecR (σ := σ) (Pre C s (sknParams.zip [cellA C ob, BitVec.ofNat 64 ds.length,
      BitVec.ofNat 64 j])) skipNBody s (pure (skipNI s.store ds j)) (PostIx C) := by
  intro j
  induction h : ds.length - j generalizing j with
  | zero =>
    intro hj
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [pdX] sknParams _ (by decide) (by decide)) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sknParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j ds.length (by omega) (by omega)] <;> omega) (fun h => absurd rfl h) (fun _ => ?_)
    have e : skipNI s.store ds j = j := by unfold skipNI; rw [dif_neg (by omega)]
    rw [e]
    exact specR_returnI _ _ (by simp +decide [sev, Env.get, sknParams, ctxEnv]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro hj
    have hjl : j < ds.length := by omega
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [pdX] sknParams _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sknParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j ds.length (by omega) (by omega), hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_roleI hok hc pdX (vv pdB) (vv pdJ) ob ds hr j hjl (by omega) (by decide)
      (by simp +decide [sev, Env.get, sknParams, ctxEnv]) (by simp +decide [sev, Env.get, sknParams, ctxEnv]) ?_
    have hrl := pRole_lt s.store ds[j]
    by_cases e : pRole s.store ds[j] = 1
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sknParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) 1 (by omega) (by omega), e])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have es : skipNI s.store ds j = j := by
        conv_lhs => unfold skipNI
        rw [dif_pos hjl, if_pos e]
      rw [es]
      exact specR_returnI _ _ (by simp +decide [sev, Env.get, sknParams, ctxEnv]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sknParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) 1 (by omega) (by omega), e])
        (fun h => absurd rfl h) (fun _ => ?_)
      have es : skipNI s.store ds j = skipNI s.store ds (j + 1) := by
        conv_lhs => unfold skipNI
        rw [dif_pos hjl, if_neg e]
      rw [es]
      refine specR_callPure (C := C) pdX fSkipN sknParams [vv pdB, vv pdM, .op .add [vv pdJ, .const 1]] skipNBody
        [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (j + 1)] (skipNI s.store ds (j + 1))
        (by decide) rfl (by decide) hc.skipN
        ⟨by simp +decide [sev, Env.get, sknParams, ctxEnv], by simp +decide [sev, Env.get, sknParams, ctxEnv],
          by simp +decide [sev, Env.get, sknParams, ctxEnv]; exact word_add1_eq j, trivial⟩
        (PostIx C) (fun a w _ H' => H' = C.H ∧ w = BitVec.ofNat 64 a)
        (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sknParams _ rfl hlk) (ih (j + 1) (by omega) (by omega)))
        (fun w H' _ ⟨eH, hw⟩ => ?_)
      subst eH; subst hw
      exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
