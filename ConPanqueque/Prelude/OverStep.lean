import ConPanqueque.Prelude.Keep

/-! # The override pass's pieces: its locals, slot addresses, and a prelude record's key

* `ovVars`, `offE`/`slotE` (a registry slot's address) and their evaluation lemmas;
* `keyP`: the key handle of the record at `ovP` (a value record's name; a block's first member's
  name), hanging on an empty block (`keyP_step`);
* `step_whileCE`: a loop as a step, with an invariant over the context and the environment. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def ovN := ofString "ov_n"
def ovNP := ofString "ov_np"
def ovJ := ofString "ov_j"
def ovK := ofString "ov_k"
def ovW := ofString "ov_w"
def ovP := ofString "ov_p"
def ovD := ofString "ov_d"
def ovT := ofString "ov_t"
def ovB := ofString "ov_b"
def ovO := ofString "ov_o"
def ovKey := ofString "ov_key"
def ovDrop := ofString "ov_drop"
def ovA := ofString "ov_a"
def ovX := ofString "ov_x"
def ovFL := ofString "ov_fl"
def ovR2 := ofString "ov_r2"
def ovQ := ofString "ov_q"
def ovQN := ofString "ov_qn"
def ovQB := ofString "ov_qb"
def ovQX := ofString "ov_qx"
/-- The pass's locals. -/
def ovVars : List MlS := [ovN, ovNP, ovJ, ovK, ovW, ovP, ovD, ovT, ovB, ovO, ovKey, ovDrop, ovA, ovX, ovFL, ovR2,
  ovQ, ovQN, ovQB, ovQX]

/-- `x + 8 k`. -/
def offE (x : MlS) (k : Nat) : ExpHOL 64 := .op .add [vv x, .const (BitVec.ofNat 64 (8 * k))]

/-- `x + 8 y + 8 k`. -/
def slotE (x y : MlS) (k : Nat) : ExpHOL 64 :=
  .op .add [vv x, .op .add [.shift .lsl (vv y) (.const 3), .const (BitVec.ofNat 64 (8 * k))]]

theorem sev_off (Γ : Env) (C : Ctx) (x : MlS) (o k : Nat) (hx : Γ.get x = some (cellA C o)) :
    sev Γ (offE x k) = some (cellA C (o + k)) := by
  simp only [offE, sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, cellA_add]

theorem sev_slot (Γ : Env) (C : Ctx) (x y : MlS) (o i k : Nat) (hx : Γ.get x = some (cellA C o))
    (hy : Γ.get y = some (BitVec.ofNat 64 i)) (hi : 8 * i < 2 ^ 64) :
    sev Γ (slotE x y k) = some (cellA C (o + k + i)) := by
  simp only [slotE, sev, vv, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide, ite_true]
  rw [shl3 i hi, show o + k + i = o + (i + k) by omega, cellA_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.mul_add, Nat.add_mod]

theorem sev_eqC (Γ : Env) (x : MlS) (n : Nat) (a : BitVec 64) (hx : Γ.get x = some a) :
    sev Γ (.cmp .equal (vv x) (.const (BitVec.ofNat 64 n))) = some (if a = BitVec.ofNat 64 n then 1 else 0) :=
  ConPanqueque.Start.sev_eqW Γ (vv x) (.const _) a _ (by simpa [sev, vv] using hx) rfl

theorem ite10_ne {p : Prop} [Decidable p] (h : (if p then (1 : BitVec 64) else 0) ≠ 0) : p := by
  by_cases e : p
  · exact e
  · simp [e] at h

theorem ite10_eq {p : Prop} [Decidable p] (h : (if p then (1 : BitVec 64) else 0) = 0) : ¬ p := by
  intro e; simp [e] at h

theorem step_cont {P Q R : PState σ → Prop} {c1 c2 : ProgHOL 64} (h1 : Step P c1 Q)
    (h2 : ∀ t, Q t → Step (fun u => u = t) c2 R) : Step P (.seq c1 c2) R :=
  step_seq h1 (fun t ht => h2 t ht t rfl)

theorem step_here {P R : PState σ → Prop} {c : ProgHOL 64} {t : PState σ} (h : Step P c R) (ht : P t) :
    Step (fun u => u = t) c R := fun u hu => by subst hu; exact h u ht

theorem specR_cont {α : Type} {P Q : PState σ → Prop} {c1 c2 : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (h1 : Step P c1 Q)
    (h2 : ∀ t, Q t → SpecR (fun u => u = t) c2 s m R) : SpecR P (.seq c1 c2) s m R :=
  specR_step h1 (fun t ht => h2 t ht t rfl)

theorem specR_here {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} {t : PState σ} (h : SpecR P c s m R) (ht : P t) :
    SpecR (fun u => u = t) c s m R := fun u hu => by subst hu; exact h u ht

theorem specR_loadW {α : Type} {C : Ctx} {s : AState} {Γ : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (e : ExpHOL 64) (j : Nat) (w : BitVec 64)
    (hw : C.H[j]? = some w) (hx : x ∈ D) (he : sev Γ e = some (cellA C j))
    (h : SpecR (Inv C s ((x, w) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ [] D) (.seq (.assign .local x (.load .one e)) rest) s m R := by
  have hj : j < C.H.length := by
    by_cases hj : j < C.H.length
    · exact hj
    · rw [List.getElem?_eq_none (by omega)] at hw; cases hw
  refine specR_heapLoadI x e j hj hx he ?_
  have : C.H[j] = w := by rw [List.getElem?_eq_getElem hj] at hw; exact Option.some.inj hw
  rw [this]; exact h

theorem lt_of_get {H : List (BitVec 64)} {j : Nat} {w : BitVec 64} (h : H[j]? = some w) : j < H.length := by
  by_cases hj : j < H.length
  · exact hj
  · rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem getElem_of_get {H : List (BitVec 64)} {j : Nat} {w : BitVec 64} (h : H[j]? = some w) :
    H[j]'(lt_of_get h) = w := by
  rw [List.getElem?_eq_getElem (lt_of_get h)] at h; exact Option.some.inj h

/-- `x := *(e)` at a cell whose word is known. -/
theorem step_loadW {C : Ctx} {s : AState} {Γ : Env} {D : List MlS} (x : MlS) (e : ExpHOL 64) (j : Nat)
    (w : BitVec 64) (hw : C.H[j]? = some w) (hx : x ∈ D) (he : sev Γ e = some (cellA C j)) :
    Step (Inv (σ := σ) C s Γ [] D) (.assign .local x (.load .one e)) (Inv C s ((x, w) :: Γ) [] D) := by
  have := T.step_heapLoadI (σ := σ) (C := C) (s := s) (M := []) x e j (lt_of_get hw) hx he
  rwa [getElem_of_get hw] at this

theorem name_cons_val (ci : IConstantInfo) : ci.name = ci.toConstantVal.name := by
  cases ci <;> rfl

/-- The key: a value record's name, a block's first member's name. -/
def keyP : ProgHOL 64 :=
  .seq (.assign .local ovT (.load .one (vv ovP)))
  (.ite (.cmp .equal (vv ovT) (.const 4))
    (.seq (.assign .local ovB (.load .one (offE ovP 2)))
    (.seq (.assign .local ovO (.load .one (vv ovB)))
    (.seq (.ite (.cmp .equal (vv ovO) (.const 0)) hang .skip)
    (.seq (.assign .local ovO (.load .one (offE ovB 1)))
      (.assign .local ovKey (.load .one (offE ovO 1)))))))
    (.assign .local ovKey (.load .one (offE ovP 1))))

theorem get_cons_ne (Γ : Env) (x y : MlS) (v : BitVec 64) (h : y ≠ x) : T.Env.get ((x, v) :: Γ) y = Γ.get y := by
  simp (config := {decide := true}) [T.Env.get_cons, h]

theorem keyP_step {C : Ctx} {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x ∈ ovVars, x ∈ D)
    {F o : Nat} {p : IDeclaration} (hr : RecEnc C F C.H o p) (hP : Γ.get ovP = some (cellA C o)) :
    Step (Inv (σ := σ) C s Γ [] D) keyP (fun t => ∃ k Γ', p.names.head? = some k ∧
      (∀ y, y ≠ ovT → y ≠ ovB → y ≠ ovO → y ≠ ovKey → Γ'.get y = Γ.get y) ∧
      Γ'.get ovKey = some (Enc.idxW k) ∧ Inv C s Γ' [] D t) := by
  have hT := recEnc_tag hr
  refine step_seq (step_loadW ovT (vv ovP) o _ hT (hD _ (by simp [ovVars])) (by simpa [sev, vv] using hP)) ?_
  refine step_ifI _ _ (sev_eqC _ ovT 4 (BitVec.ofNat 64 (tagOf p)) (by simp (config := {decide := true}) [T.Env.get_cons])) (fun h4 => ?_)
    (fun h4 => ?_)
  · -- a block
    have ht4 : tagOf p = 4 := by
      refine Classical.byContradiction fun hne => ?_
      have := tagOf_lt p
      apply h4; rw [if_neg]; intro e
      exact hne (tagOf_inj (tagOf_lt p) (by omega) e)
    cases p with
    | indDecl block nP =>
      obtain ⟨-, -, -, -, ob, hob, h3, h4', -⟩ := hr
      obtain ⟨os, hlen, hblk, hcie, -⟩ := h4' C.H (fun _ _ _ h => h)
      refine step_seq (step_loadW ovB (offE ovP 2) (o + 2) _ h3 (hD _ (by simp [ovVars]))
        (sev_off _ C ovP o 2 (by simp (config := {decide := true}) [T.Env.get_cons, hP]))) ?_
      have hB : T.Env.get ((ovB, cellA C ob) :: (ovT, BitVec.ofNat 64 (tagOf (IDeclaration.indDecl block nP))) :: Γ)
          ovB = some (cellA C (ob + 0)) := by simp (config := {decide := true}) [T.Env.get_cons]
      refine step_seq (step_loadW ovO (vv ovB) ob _ hblk.1 (hD _ (by simp [ovVars])) (by simpa [sev, vv] using hB)) ?_
      let Γb : Env := (ovO, BitVec.ofNat 64 (List.map (cellA C) os).length) :: (ovB, cellA C ob) ::
        (ovT, BitVec.ofNat 64 (tagOf (IDeclaration.indDecl block nP))) :: Γ
      refine step_cont (Q := fun t => block ≠ [] ∧ Inv C s Γb [] D t)
        (step_ifI _ _ (sev_eqC _ ovO 0 (BitVec.ofNat 64 (List.map (cellA C) os).length)
          (by simp (config := {decide := true}) [T.Env.get_cons]))
        (fun _ => step_hangI) (fun h0 => fun t ht => (step_skipI t ht).imp id (fun ⟨a, b⟩ => ⟨a, fun e => by
          subst e; simp at hlen; subst hlen; exact ite10_eq h0 rfl, b⟩))) (fun t ⟨hne, htb⟩ => ?_)
      refine step_here ?_ htb
      have hos : 0 < os.length := by
        rw [hlen]; cases block with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hb0 := hblk.2 0 (by simpa using hos)
      try simp only [List.getElem_map] at hb0
      refine step_seq (step_loadW ovO (offE ovB 1) (ob + 1 + 0) _ hb0 (hD _ (by simp [ovVars]))
        (sev_off _ C ovB ob _ (by simp (config := {decide := true}) [Γb, T.Env.get_cons]))) ?_
      have hc := hcie 0 (by rw [← hlen]; exact hos) hos
      have hn := hc.1.1
      refine fun t ht => (step_loadW ovKey (offE ovO 1) (os[0] + 1) _ hn (hD _ (by simp [ovVars]))
        (sev_off _ C ovO _ 1 (by simp (config := {decide := true}) [T.Env.get_cons])) t ht).imp id (fun ⟨hn', hq⟩ => ⟨hn', ?_⟩)
      refine ⟨block[0].name, _, ?_, ?_, by simp (config := {decide := true}) [T.Env.get_cons, name_cons_val], hq⟩
      · cases block with
        | nil => exact absurd rfl hne
        | cons b bs => simp [IDeclaration.names]
      · intro y h1 h2 h3 h4
        simp (config := {decide := true}) [Γb, T.Env.get_cons, h1, h2, h3, h4]
    | _ => simp [tagOf] at ht4
  · -- a value record
    have hv : isVal p = true := by
      cases p <;> simp_all [isVal, tagOf]
    have hcv := recEnc_cv hr hv
    obtain ⟨ol, -, hn, -⟩ := hcv
    refine fun t ht => (step_loadW ovKey (offE ovP 1) (o + 1) _ hn (hD _ (by simp [ovVars]))
      (sev_off _ C ovP o 1 (by simp (config := {decide := true}) [T.Env.get_cons, hP])) t ht).imp id
      (fun ⟨hn', hq⟩ => ⟨hn', ?_⟩)
    refine ⟨(cvOf p).name, _, by rw [names_val hv, valName_cvOf p hv]; rfl, ?_, by simp (config := {decide := true}) [T.Env.get_cons], hq⟩
    intro y h1 h2 h3 h4
    simp (config := {decide := true}) [T.Env.get_cons, h1, h4]

theorem regAt {C : Ctx} {F rb capD : Nat} {decls : Array IDeclaration} (hdr : DeclsRel C F rb capD C.H decls)
    (k : Nat) (hk : k < decls.size) : ∃ o, C.H[rb + 1 + k]? = some (cellA C o) ∧ RecEnc C F C.H o decls[k] :=
  hdr.2.2.2.2 k hk

theorem name_of_val {C : Ctx} {F : Nat} {H : List (BitVec 64)} {o : Nat} {d : IDeclaration} (h : RecEnc C F H o d)
    (hv : isVal d = true) : H[o + 1]? = some (Enc.idxW (valName d)) := by
  obtain ⟨ol, -, hn, -⟩ := recEnc_cv h hv
  rw [valName_cvOf d hv]; exact hn

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem sev_eqv (Γ : Env) (x y : MlS) (a b : BitVec 64) (hx : Γ.get x = some a) (hy : Γ.get y = some b) :
    sev Γ (.cmp .equal (vv x) (vv y)) = some (if a = b then 1 else 0) :=
  ConPanqueque.Start.sev_eqW Γ (vv x) (vv y) a b (by simpa [sev, vv] using hx) (by simpa [sev, vv] using hy)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- A loop as a step, with an invariant over the context and the environment. -/
theorem step_whileCE {s : AState} {D : List MlS} (c : ExpHOL 64) (body : ProgHOL 64)
    (I Q : Ctx → Env → Prop) (C0 : Ctx) (Γ0 : Env) (h0 : I C0 Γ0)
    (hc : ∀ C Γ, I C Γ → ∃ w, sev Γ c = some w ∧ (w = 0 → Q C Γ) ∧
      (w ≠ 0 → Step (σ := σ) (Inv C s Γ [] D) body (fun t => ∃ C' Γ', I C' Γ' ∧ Inv C' s Γ' [] D t))) :
    Step (σ := σ) (Inv C0 s Γ0 [] D) (.while c body) (fun t => ∃ C Γ, Q C Γ ∧ Inv C s Γ [] D t) := by
  intro t ht
  exact while_stop (σ := σ) c body (fun u => ∃ C Γ, I C Γ ∧ Inv C s Γ [] D u)
    (fun u => ∃ C Γ, Q C Γ ∧ Inv C s Γ [] D u)
    (by
      intro u ⟨C, Γ, hI, hu⟩
      obtain ⟨w, hw, h0', h1⟩ := hc C Γ hI
      refine ⟨w, ?_, fun e => ⟨C, Γ, h0' e, hu⟩, fun hn _ => ?_⟩
      · simp only [evalHOLFinite]; exact inv_ev hu hw
      · exact h1 hn _ (inv_decClock hu)) t ⟨C0, Γ0, h0, ht⟩

theorem sev_lowerV (Γ : Env) (x y : MlS) (a b : Nat) (hx : Γ.get x = some (BitVec.ofNat 64 a))
    (hy : Γ.get y = some (BitVec.ofNat 64 b)) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    sev Γ (.cmp .lower (vv x) (vv y)) = some (bw (a < b)) :=
  sev_lower Γ (vv x) (vv y) a b (by simpa [sev, vv] using hx) (by simpa [sev, vv] using hy) ha hb

theorem bw_ne0' {p : Prop} [Decidable p] (h : bw p ≠ 0) : p := by
  by_cases e : p
  · exact e
  · simp [bw, e] at h

theorem bw_eq0' {p : Prop} [Decidable p] (h : bw p = 0) : ¬ p := by
  intro e; simp [bw, e] at h

theorem sev_succV (Γ : Env) (x : MlS) (i : Nat) (hx : Γ.get x = some (BitVec.ofNat 64 i)) :
    sev Γ (.op .add [vv x, .const 1]) = some (BitVec.ofNat 64 (i + 1)) := by
  simp only [sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem isVal_of_tag {d : IDeclaration} (h : tagOf d ≠ 4) : isVal d = true := by
  cases d <;> simp_all [tagOf, isVal]

end ConPanqueque.Prelude
