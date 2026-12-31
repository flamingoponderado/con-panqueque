import ConPanqueque.Lift.Trial.NodeDen
import ConPanqueque.Lift.Trial.RecTop

/-!
# Trial: which literals are supported

`fe_lits_upd` looks up the constants a literal needs and sets three flags.  **`lits_upd_wp`**: afterwards each flag is exactly what con-leche computes from the
environment (`natLitStored`, `byteLitStored`, `strLitStored`).  **`lits_wp`**: `fe_lits`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms NEnt NRec absN absNRow NodesOK)

variable {σ : Type}

/-- The kind byte of a constant's row says whether the environment has the constant. -/
def Kinds (C : Ctx) (m : W → W) (A : Atoms) (env : Env) : Prop :=
  ∀ c, c < 2 ^ 27 → ∃ w k, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C m (94489280512 + w <<< (7 : Nat)) = some k ∧
    (k ≠ 0 ↔ (env.find? (A.name c)).isSome = true) ∧ (94489280512 + w <<< (7 : Nat) : W).toNat < 98784247808 ∧ 94489280512 ≤ (94489280512 + w <<< (7 : Nat) : W).toNat

/-- The cells of the names a literal needs. -/
def litCells : List (W × Name) := [(68719477248, natName), (68719477256, natZeroName), (68719477264, natSuccName),
  (68719477424, byteArrayName), (68719477432, byteArrayMkName), (68719477440, arrayName), (68719477448, arrayMkName), (68719477456, uint8Name),
  (68719477464, uint8OfNatName), (68719477472, listName), (68719477480, listNilName), (68719477488, listConsName),
  (68719477400, stringName), (68719477408, stringOfByteArrayName)]

/-- The flags of the literals and the cells they are computed from: a set flag is right (it may still be missing, right after a constant is stored). -/
structure LitO (m : W → W) (A : Atoms) (env : Env) : Prop where
  fN : m 68719476792 ≠ 0 → natLitStored env = true
  fB : m 68719476800 ≠ 0 → byteLitStored env = true
  fS : m 68719476808 ≠ 0 → strLitStored env = true
  cell : ∀ p N, (p, N) ∈ litCells → ∃ c, m p = nw c ∧ 0 < c ∧ c < 2 ^ 27 ∧ A.name c = N

/-- The flags are exact. -/
def LitX (m : W → W) (env : Env) : Prop :=
  (m 68719476792 ≠ 0 ↔ natLitStored env = true) ∧ (m 68719476800 ≠ 0 ↔ byteLitStored env = true) ∧ (m 68719476808 ≠ 0 ↔ strLitStored env = true)

/-- **The flags of the literals are exact.** -/
structure LitI (m : W → W) (A : Atoms) (env : Env) : Prop where
  fN : m 68719476792 ≠ 0 ↔ natLitStored env = true
  fB : m 68719476800 ≠ 0 ↔ byteLitStored env = true
  fS : m 68719476808 ≠ 0 ↔ strLitStored env = true
  cell : ∀ p N, (p, N) ∈ litCells → ∃ c, m p = nw c ∧ 0 < c ∧ c < 2 ^ 27 ∧ A.name c = N

theorem LitI.toO {m : W → W} {A : Atoms} {env : Env} (h : LitI m A env) : LitO m A env := ⟨h.fN.1, h.fB.1, h.fS.1, h.cell⟩
theorem LitO.toI {m : W → W} {A : Atoms} {env : Env} (h : LitO m A env) (x : LitX m env) : LitI m A env := ⟨x.1, x.2.1, x.2.2, h.cell⟩

/-- The three flags. -/
def LitC (q : W) : Prop := q = 68719476792 ∨ q = 68719476800 ∨ q = 68719476808

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {env : Env}

theorem litCells_num {p : W} {N : Name} (h : (p, N) ∈ litCells) : ¬ LitC p ∧ p.toNat % 8 = 0 ∧ 68719477248 ≤ p.toNat ∧ p.toNat < 68719477496 := by
  simp only [litCells, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, -⟩ := h <;> unfold LitC <;> decide

theorem LitO.set {m m' : W → W} (h : LitO m A env) (hm : ∀ q, ¬ LitC q → m' q = m q) (h1 : m' 68719476792 ≠ 0 → natLitStored env = true)
    (h2 : m' 68719476800 ≠ 0 → byteLitStored env = true) (h3 : m' 68719476808 ≠ 0 → strLitStored env = true) : LitO m' A env :=
  ⟨h1, h2, h3, fun p N hp => by rw [hm p (litCells_num hp).1]; exact h.cell p N hp⟩

theorem Kinds.congr {m m' : W → W} (h : Kinds C m A env) (hm : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 103079215104 → m' q = m q) : Kinds C m' A env := by
  intro c hc
  obtain ⟨w, k, h1, h2, h3, h4, h5⟩ := h c hc
  have e : (98784247808 + nw c <<< (2 : Nat) : W).toNat = 98784247808 + 4 * c := cxA hc
  refine ⟨w, k, (ld32_congr (by omega) (hm _ ?_ ?_)).trans h1, ?_, h3, h4, h5⟩
  · rw [align8_toNat]; omega
  · rw [align8_toNat]; omega
  · rw [ld8_congr (hm _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))]; exact h2

theorem decl1_wp (hD : DomAll C) {s : St σ} (hK : Kinds C s.mem A env) (hL : LitO s.mem A env) {p : W} {N : Name} (hp : (p, N) ∈ litCells) :
    wp (Nm.l_fe_decl1 C p) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = if (env.find? N).isSome then 1 else 0) X s := by
  obtain ⟨c, e, c0, c1, rfl⟩ := hL.cell p N hp
  obtain ⟨w, k, h1, h2, h3, -⟩ := hK c c1
  obtain ⟨-, p8, p1, p2⟩ := litCells_num hp
  show wp (Nm.s_fe_decl1 C p).1 _ _ _
  dsimp only [Nm.s_fe_decl1]
  refine wp_ev (a := nw c) (by rw [ld64_dom (hD p p8 (by omega) (by omega)), e]) (wp_ite (fun q => absurd (nw_inj32 (a := c) (b := 0) (by omega) (by decide) q) (by omega)) fun _ => ?_)
  refine wp_ev (a := w) h1 (wp_ev (a := k) h2 (wp_ite (fun q => wp_pure ⟨rfl, rfl, ?_⟩) fun q => wp_pure ⟨rfl, rfl, ?_⟩))
  · rw [ite_eq_right fun z => (h3.2 z) q]
  · rw [ite_eq_left (h3.1 q)]

theorem ind3 {a b c : Bool} : ((if a then (1 : W) else 0) &&& (if b then 1 else 0) &&& (if c then 1 else 0) = 0) ↔ (a && b && c) = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem ind2 {a b : Bool} : ((if a then (1 : W) else 0) &&& (if b then 1 else 0) = 0) ↔ (a && b) = false := by
  cases a <;> cases b <;> decide

/-- The names of the loop of the byte array literals. -/
def byteNs : List Name := [byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name, uint8OfNatName, listName, listNilName, listConsName]

theorem byteNs_cell {i : Nat} {N : Name} (h : byteNs[i]? = some N) : ((68719477424 + nw (8 * i) : W), N) ∈ litCells := by
  have hi : i < 9 := (List.getElem?_eq_some_iff.mp h).1
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := Option.some.inj h <;> simp [litCells, nw]

theorem byteNs_all : byteLitStored env = (natLitStored env && byteNs.all fun N => (env.find? N).isSome) := by
  simp only [byteLitStored, byteNs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- **The flags are brought up to date.** -/
theorem lits_upd_wp (hD : DomAll C) {s : St σ} (hK : Kinds C s.mem A env) (hL : LitO s.mem A env) :
    wp (Nm.l_fe_lits_upd C) (fun _ s' => s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ LitO s'.mem A env ∧ LitX s'.mem env) X s := by
  have hd : ∀ p : W, p.toNat % 8 = 0 → 68719476736 ≤ p.toNat → p.toNat < 68719477496 → C.dom p = true := fun p h1 h2 h3 => hD p h1 (by omega) (by omega)
  have dN := hd 68719476792 (by decide) (by decide) (by decide); have dB := hd 68719476800 (by decide) (by decide) (by decide)
  have dS := hd 68719476808 (by decide) (by decide) (by decide)
  have kc : ∀ {m m' : W → W}, (∀ q, ¬ LitC q → m' q = m q) → ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 103079215104 → m' q = m q := fun h q h1 _ =>
    h q (by rintro (rfl | rfl | rfl) <;> exact absurd h1 (by decide))
  have b2n : byteLitStored env = true → natLitStored env = true := fun h => by rw [byteNs_all, Bool.and_eq_true] at h; exact h.1
  have s2b : strLitStored env = true → byteLitStored env = true := fun h => by
    simp only [strLitStored, Bool.and_eq_true] at h; exact h.1.1
  show wp (Nm.s_fe_lits_upd C).1 _ _ _
  dsimp only [Nm.s_fe_lits_upd]
  refine wp_ev (a := s.mem 68719476792) (ld64_dom dN) (wp_retS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ LitO s'.mem A env ∧
    natLitStored env = true ∧ s'.mem 68719476792 ≠ 0) ?_ ?_))
  · refine wp_ite (fun h0 => ?_) fun h0 => wp_pure ⟨rfl, fun _ _ => rfl, hL, hL.fN h0, h0⟩
    refine wp_call ((decl1_wp (A := A) (env := env) hD (s := s.dec) hK hL (N := natName) (by simp [litCells])).imp (fun w s1 ⟨e1, f1, g1⟩ => ?_) (fun _ _ _ x => wp_throw x))
    refine wp_popS (wp_call ((decl1_wp (A := A) (env := env) hD (s := s1.dec) (by rw [St.dec_mem, e1]; exact hK) (by rw [St.dec_mem, e1]; exact hL) (N := natZeroName)
      (by simp [litCells])).imp (fun w2 s2 ⟨e2, f2, g2⟩ => ?_) (fun _ _ _ x => wp_throw x)))
    refine wp_popS (wp_call ((decl1_wp (A := A) (env := env) hD (s := s2.dec) (by rw [St.dec_mem, e2, St.dec_mem, e1]; exact hK) (by rw [St.dec_mem, e2, St.dec_mem, e1]; exact hL)
      (N := natSuccName) (by simp [litCells])).imp (fun w3 s3 ⟨e3, f3, g3⟩ => ?_) (fun _ _ _ x => wp_throw x)))
    have em : s3.mem = s.mem := by rw [e3, St.dec_mem, e2, St.dec_mem, e1]; rfl
    have ef : s3.ffi = s.ffi := by rw [f3]; show s2.ffi = _; rw [f2]; show s1.ffi = _; rw [f1]; rfl
    have ex : natLitStored env = true ↔ ¬ (w &&& w2 &&& w3 = 0) := by
      rw [g1, g2, g3, ind3, natLitStored]; simp only [Bool.not_eq_false]
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_upd (m := upd1 s.mem 68719476792 1) (by rw [em]; exact st64_dom dN) (wp_pure ?_)
    · have nN : ¬ natLitStored env = true := fun z => ex.1 z q
      refine ⟨ef, fun _ _ => by rw [em], em ▸ hL, ?_⟩
      rw [em]
      exact ⟨⟨hL.fN, fun z => absurd z nN⟩, ⟨hL.fB, fun z => absurd (b2n z) nN⟩, ⟨hL.fS, fun z => absurd (b2n (s2b z)) nN⟩⟩
    · have u1 : ∀ q, ¬ LitC q → upd1 s.mem 68719476792 1 q = s.mem q := fun q hq => upd1_ne _ _ fun e => hq (.inl e)
      exact ⟨ef, u1, hL.set u1 (fun _ => ex.2 q) (fun z => hL.fB (by change upd1 s.mem 68719476792 1 68719476800 ≠ 0 at z; rwa [upd1_ne _ _ (by decide)] at z))
        (fun z => hL.fS (by change upd1 s.mem 68719476792 1 68719476808 ≠ 0 at z; rwa [upd1_ne _ _ (by decide)] at z)),
        ex.2 q, by show upd1 s.mem 68719476792 1 68719476792 ≠ 0; rw [upd1_self]; decide⟩
  rintro x s1 ⟨f1, u1, hL1, nN, zN⟩
  have hK1 : Kinds C s1.mem A env := hK.congr (kc u1)
  refine wp_ev (a := s1.mem 68719476800) (ld64_dom dB) (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ LitO s'.mem A env ∧
    byteLitStored env = true ∧ s'.mem 68719476792 ≠ 0 ∧ s'.mem 68719476800 ≠ 0) ?_ ?_)
  · refine wp_ite (fun h0 => ?_) fun h0 => wp_pure ⟨f1, u1, hL1, hL1.fB h0, zN, h0⟩
    refine wp_popS (wp_seqI (fun _ s' => s'.mem = s1.mem ∧ s'.ffi = s1.ffi ∧ (byteNs.all fun N => (env.find? N).isSome) = true) ?_ ?_)
    · refine wp_while (fun vs s' => ∃ i, i ≤ 9 ∧ vs = (68719477424 + nw (8 * i)) :: x ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi ∧
        ((byteNs.take i).all fun N => (env.find? N).isSome) = true) ?_ ⟨0, by decide, by simp [nw], rfl, rfl, rfl⟩
      rintro vs s2 ⟨i, hi, rfl, em, ef, ha⟩
      have en : (68719477424 + nw (8 * i) : W).toNat = 68719477424 + 8 * i := by
        rw [BitVec.toNat_add, show (68719477424 : W).toNat = 68719477424 from rfl, nw, BitVec.toNat_ofNat]; omega
      have hle : (68719477424 + nw (8 * i) : W) ≤ 68719477488 ↔ i < 9 := by
        rw [BitVec.le_def, en, show (68719477488 : W).toNat = 68719477488 from rfl]; omega
      refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
      · have : i = 9 := by
          by_cases c : i < 9
          · rw [show ((68719477424 + nw (8 * i)) :: x : List W).getD 0 0 = 68719477424 + nw (8 * i) from rfl, ite_eq_left (hle.2 c)] at q; exact absurd q (by decide)
          · omega
        subst this
        exact ⟨em, ef, ha⟩
      · have hi9 : i < 9 := by
          by_cases c : i < 9
          · exact c
          · rw [show ((68719477424 + nw (8 * i)) :: x : List W).getD 0 0 = 68719477424 + nw (8 * i) from rfl, ite_eq_right (fun z => c (hle.1 z))] at q; exact absurd rfl q
        obtain ⟨N, hN⟩ : ∃ N, byteNs[i]? = some N := ⟨_, List.getElem?_eq_getElem hi9⟩
        show wp (PM.call (Nm.l_fe_decl1 C (68719477424 + nw (8 * i))) _ _) _ _ _
        refine wp_call ((decl1_wp (A := A) (env := env) hD (s := s2.dec.dec) (by show Kinds C s2.mem A env; rw [em]; exact hK1) (by show LitO s2.mem A env; rw [em]; exact hL1)
          (byteNs_cell hN)).imp (fun w s3 ⟨e3, f3, g3⟩ => ?_) (fun _ _ _ x => wp_throw x))
        have em3 : s3.mem = s1.mem := e3.trans em
        have ef3 : s3.ffi = s1.ffi := f3.trans ef
        refine wp_ite (fun z => wp_pure ?_) fun z => wp_pure ⟨i + 1, hi9, ?_, em3, ef3, ?_⟩
        · have nB : ¬ byteLitStored env = true := fun h => by
            rw [byteNs_all, Bool.and_eq_true, List.all_eq_true] at h
            rw [g3, ite_eq_left (h.2 N (List.mem_of_getElem? hN))] at z; exact absurd z (by decide)
          refine ⟨ef3.trans f1, fun q hq => by rw [em3]; exact u1 q hq, em3 ▸ hL1, ?_⟩
          rw [em3]
          exact ⟨⟨hL1.fN, fun _ => zN⟩, ⟨hL1.fB, fun z => absurd z nB⟩, ⟨hL1.fS, fun z => absurd (s2b z) nB⟩⟩
        · show (68719477424 + nw (8 * i) + 8) :: x = _
          refine congrArg (· :: x) (BitVec.eq_of_toNat_eq ?_)
          rw [BitVec.toNat_add, en, BitVec.toNat_add, show (68719477424 : W).toNat = 68719477424 from rfl, nw, BitVec.toNat_ofNat, show (8 : W).toNat = 8 from rfl]; omega
        · rw [List.take_add_one, hN, List.all_append, ha]
          by_cases c : (env.find? N).isSome = true
          · simp [c]
          · rw [g3, ite_eq_right c] at z; exact absurd rfl z
    · rintro y s2 ⟨em, ef, ha⟩
      have hB : byteLitStored env = true := by rw [byteNs_all, nN, ha]; rfl
      refine wp_upd (m := upd1 s1.mem 68719476800 1) (by rw [em]; exact st64_dom dB) (wp_pure ?_)
      have u2 : ∀ q, ¬ LitC q → upd1 s1.mem 68719476800 1 q = s1.mem q := fun q hq => upd1_ne _ _ fun e => hq (.inr (.inl e))
      exact ⟨ef.trans f1, fun q hq => (u2 q hq).trans (u1 q hq),
        hL1.set u2 (fun _ => nN) (fun _ => hB) (fun z => hL1.fS (by change upd1 s1.mem 68719476800 1 68719476808 ≠ 0 at z; rwa [upd1_ne _ _ (by decide)] at z)), hB,
        by show upd1 s1.mem 68719476800 1 68719476792 ≠ 0; rw [upd1_ne _ _ (by decide)]; exact zN,
        by show upd1 s1.mem 68719476800 1 68719476800 ≠ 0; rw [upd1_self]; decide⟩
  rintro x s2 ⟨f2, u2, hL2, hB, zN, zB⟩
  have hK2 : Kinds C s2.mem A env := hK.congr (kc u2)
  refine wp_ev (a := s2.mem 68719476808) (ld64_dom dS) (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ LitO s'.mem A env ∧
    strLitStored env = true ∧ s'.mem 68719476792 ≠ 0 ∧ s'.mem 68719476800 ≠ 0 ∧ s'.mem 68719476808 ≠ 0) ?_ ?_)
  · refine wp_ite (fun h0 => ?_) fun h0 => wp_pure ⟨f2, u2, hL2, hL2.fS h0, zN, zB, h0⟩
    refine wp_call ((decl1_wp (A := A) (env := env) hD (s := s2.dec) hK2 hL2 (N := stringName) (by simp [litCells])).imp (fun w s3 ⟨e3, f3, g3⟩ => ?_) (fun _ _ _ x => wp_throw x))
    refine wp_popS (wp_call ((decl1_wp (A := A) (env := env) hD (s := s3.dec) (by rw [St.dec_mem, e3]; exact hK2) (by rw [St.dec_mem, e3]; exact hL2) (N := stringOfByteArrayName)
      (by simp [litCells])).imp (fun w2 s4 ⟨e4, f4, g4⟩ => ?_) (fun _ _ _ x => wp_throw x)))
    have em : s4.mem = s2.mem := by rw [e4, St.dec_mem, e3]; rfl
    have ef : s4.ffi = s2.ffi := by rw [f4]; show s3.ffi = _; rw [f3]; rfl
    have ex : strLitStored env = true ↔ ¬ (w &&& w2 = 0) := by
      rw [g3, g4, ind2, strLitStored, hB, Bool.true_and]; simp only [Bool.not_eq_false]
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_upd (m := upd1 s2.mem 68719476808 1) (by rw [em]; exact st64_dom dS) (wp_pure ?_)
    · refine ⟨ef.trans f2, fun q hq => by rw [em]; exact u2 q hq, em ▸ hL2, ?_⟩
      rw [em]
      exact ⟨⟨hL2.fN, fun _ => zN⟩, ⟨hL2.fB, fun _ => zB⟩, ⟨hL2.fS, fun z => absurd q (ex.1 z)⟩⟩
    · have u3 : ∀ q, ¬ LitC q → upd1 s2.mem 68719476808 1 q = s2.mem q := fun q hq => upd1_ne _ _ fun e => hq (.inr (.inr e))
      exact ⟨ef.trans f2, fun q hq => (u3 q hq).trans (u2 q hq), hL2.set u3 (fun _ => nN) (fun _ => hB) (fun _ => ex.2 q), ex.2 q,
        by show upd1 s2.mem 68719476808 1 68719476792 ≠ 0; rw [upd1_ne _ _ (by decide)]; exact zN,
        by show upd1 s2.mem 68719476808 1 68719476800 ≠ 0; rw [upd1_ne _ _ (by decide)]; exact zB,
        by show upd1 s2.mem 68719476808 1 68719476808 ≠ 0; rw [upd1_self]; decide⟩
  rintro x s3 ⟨f3, u3, hL3, hS, zN, zB, zS⟩
  exact wp_pure ⟨f3, u3, hL3, ⟨hL3.fN, fun _ => zN⟩, ⟨hL3.fB, fun _ => zB⟩, ⟨hL3.fS, fun _ => zS⟩⟩

/-- What a literal of the kind `k` (0 a number, 1 bytes, 2 a string) needs. -/
def litNeed (env : Env) (k : W) : Bool := if k = 0 then natLitStored env else if k = 1 then byteLitStored env else strLitStored env

/-- **`fe_lits`.** -/
theorem lits_wp (hD : DomAll C) {s : St σ} (hK : Kinds C s.mem A env) (hL : LitI s.mem A env) (k : W) :
    wp (Nm.l_fe_lits C k) (fun w s' => s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧ LitI s'.mem A env ∧ (w ≠ 0 → litNeed env k = true)) X s := by
  have hd : ∀ p : W, p.toNat % 8 = 0 → 68719476736 ≤ p.toNat → p.toNat < 68719477496 → C.dom p = true := fun p h1 h2 h3 => hD p h1 (by omega) (by omega)
  have dN := hd 68719476792 (by decide) (by decide) (by decide); have dB := hd 68719476800 (by decide) (by decide) (by decide)
  have dS := hd 68719476808 (by decide) (by decide) (by decide)
  show wp (Nm.s_fe_lits C k).1 _ _ _
  dsimp only [Nm.s_fe_lits]
  refine wp_ev (a := s.mem 68719476808) (ld64_dom dS) (wp_retS (wp_seqI (fun vs s' => vs = [k] ∧ s'.ffi = s.ffi ∧ (∀ q, ¬ LitC q → s'.mem q = s.mem q) ∧
    LitI s'.mem A env) ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl, fun _ _ => rfl, hL⟩
    exact wp_call ((lits_upd_wp hD (s := s.dec) hK hL.toO).imp (fun w s1 ⟨e1, e2, e3, e4⟩ => wp_pure ⟨rfl, e1, e2, e3.toI e4⟩) (fun _ _ _ x => wp_throw x))
  rintro vs s1 ⟨rfl, f1, u1, hL1⟩
  show wp (if k = 0 then _ else if k = 1 then _ else _) _ _ _
  refine wp_ite (fun q => wp_ev (ld64_dom dN) (wp_pure ⟨f1, u1, hL1, fun z => ?_⟩)) fun q => wp_ite (fun q1 => wp_ev (ld64_dom dB) (wp_pure ⟨f1, u1, hL1, fun z => ?_⟩))
    fun q1 => wp_ev (ld64_dom dS) (wp_pure ⟨f1, u1, hL1, fun z => ?_⟩)
  · rw [litNeed, ite_eq_left q]; exact hL1.fN.1 z
  · rw [litNeed, ite_eq_right q, ite_eq_left q1]; exact hL1.fB.1 z
  · rw [litNeed, ite_eq_right q, ite_eq_right q1]; exact hL1.fS.1 z

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.lits_wp
